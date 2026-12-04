import ShrincsGolfCandidate.W3.Sec.SpecModel

/-!
# Wave 3 Lazy-RO Pre-Planting, Digest Tape Pre-Sampling & Planted Evaluation

This module bridges the real `worldOracle` running `w3Expand sk` on `exposedGame adversary`
from an empty cache to the pre-planted, tape-pre-sampled `tapeWorldStep sk`:

1. `w3RestLaw` and `w3MkEnv` sample `(hi, wp)` independently of `(sk, g, tape)`, where
   `wp wid` is a bounded stopping prefix (`≤ T_WOTS`) of uniform 256-bit WOTS+C digests.
2. `plantedCache sk g hi wp` pre-plants all secret PRF2 queries, all acyclic public-circuit
   queries (`siteOrd`, ordered by `siteRank`), and every WOTS+C grinding prefix `wp wid`.
   `evalSPMF_planted_eq_empty` proves this preserves the exact `evalSPMF` of `worldOracle`.
3. `tapeWorldStep sk` pops `(pos, idxs)` rows from `tape` on uncached accepting honest PoW
   trials; `evalSPMF_tapeWorld_eq_world` proves exact `evalSPMF` equivalence.
4. `eval_keygenCore_planted` and `eval_signBodyCore_planted` prove that on any cache
   extending `plantedCache`, `keygenCore` and `signBodyCore` evaluate deterministically to
   `g w3PkSource` and `(w3SignBodyPlan wp pos idxs r powCtr).map (·.2 g)` without mutating
   the cache — keeping tree heights and `T_WOTS` completely symbolic.
-/

namespace ShrincsGolfCandidate.W3.Sec.Preplant

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Sec.Occupancy
open ShrincsGolfCandidate.W3.Sec.FtsCoverage
open ShrincsGolfCandidate.W3.Sec.WotsC
open ShrincsGolfCandidate.W3.Sec.Advance
open ShrincsGolfCandidate.W3.Sec.BlindCore
open ShrincsGolfCandidate.W3.Sec.Circuit
open ShrincsGolfCandidate.W3.Sec.BlindScheme
open ShrincsGolfCandidate.W3.Sec.BlindReduction
open ShrincsGolfCandidate.W3.Sec.SpecModel

private theorem evalSPMF_bind_ignore {α β : Type} (p : ProbComp α) (q : ProbComp β) :
    𝒮[p >>= fun _ => q] = 𝒮[q] := by
  rw [evalSPMF_ext_iff]; intro z; simp [probOutput_bind_const]

private theorem evalSPMF_bind_congr {α β : Type} (p : ProbComp α) (k₁ k₂ : α → ProbComp β)
    (h : ∀ x, 𝒮[k₁ x] = 𝒮[k₂ x]) :
    𝒮[p >>= k₁] = 𝒮[p >>= k₂] := by
  rw [evalSPMF_bind, evalSPMF_bind]; congr 1; funext x; exact h x

private theorem mem_univ_toList {α : Type} [Fintype α] (x : α) :
    x ∈ (Finset.univ : Finset α).toList :=
  Finset.mem_toList.mpr (Finset.mem_univ x)

private theorem evalSPMF_prod_uniform {α β : Type} [Fintype α] [Fintype β]
    [SampleableType α] [SampleableType β] [SampleableType (α × β)] :
    𝒮[do let a ← ($ᵗ α : ProbComp α); let b ← ($ᵗ β : ProbComp β); pure (a, b)] =
    𝒮[($ᵗ (α × β) : ProbComp (α × β))] := by
  classical
  rw [evalSPMF_ext_iff]; intro ⟨a, b⟩
  simp only [probOutput_bind_eq_tsum, probOutput_pure, probOutput_uniformSample,
    Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [tsum_eq_single a]
  · rw [tsum_eq_single b]
    · simp
    · intro y hy; simp [hy.symm]
  · intro x hx
    have h0 : ∀ y : β, ((Fintype.card β : ENNReal)⁻¹ *
        if (a, b) = (x, y) then (1 : ENNReal) else 0) = 0 := by
      intro y
      have hne : (a, b) ≠ (x, y) := fun h => hx (Prod.mk.inj h).1.symm
      simp [hne]
    simp_rw [h0]
    simp

private theorem getD_map_finRange {n : Nat} {α : Type} (f : Fin n → α) (d : α) (j : Fin n) :
    ((List.finRange n).map f).getD j.val d = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [j.isLt]),
    List.getElem_map, List.getElem_finRange]
  rfl

private theorem cache_eq_of_arg {α : Type} (c : QueryCache HashSpec) (f : α → Query)
    {a b : α} {y : BitVec 256} (hab : a = b) (h : c (f b) = some y) : c (f a) = some y := by
  subst hab; exact h

/-! ### 1. Auxiliary Samplers (`W3AuxRest`, `sampleWotsPrefix`, `w3RestLaw`, `w3MkEnv`) -/

abbrev W3AuxRest := (W3PublicSite → BitVec 128) × (W3WotsId → List (BitVec 256))

/-- Sample a stopping prefix of at most `rem` uniform 256-bit WOTS+C digests, stopping at the
first entry with `wotsDigestGood y = true`. -/
def sampleWotsPrefixAux : Nat → ProbComp (List (BitVec 256))
  | 0 => pure []
  | rem + 1 => do
      let y ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      if wotsDigestGood y then
        pure [y]
      else
        (y :: ·) <$> sampleWotsPrefixAux rem

def sampleWotsPrefix : ProbComp (List (BitVec 256)) :=
  sampleWotsPrefixAux T_WOTS

/-- Structural invariant characterizing every list in the support of `sampleWotsPrefixAux rem`. -/
def ValidWotsPrefixAux : Nat → List (BitVec 256) → Prop
  | 0, ys => ys = []
  | _ + 1, [] => False
  | rem + 1, y :: ys =>
      if wotsDigestGood y then ys = [] else ValidWotsPrefixAux rem ys

abbrev ValidWotsPrefix (ys : List (BitVec 256)) : Prop :=
  ValidWotsPrefixAux T_WOTS ys

theorem mem_support_sampleWotsPrefixAux :
    ∀ (rem : Nat) (ys : List (BitVec 256)),
      ys ∈ support (sampleWotsPrefixAux rem) → ValidWotsPrefixAux rem ys
  | 0, ys, h => by
      simp only [sampleWotsPrefixAux, support_pure, Set.mem_singleton_iff] at h
      exact h
  | rem + 1, ys, h => by
      simp only [sampleWotsPrefixAux, mem_support_bind_iff] at h
      obtain ⟨y, _, hy⟩ := h
      split_ifs at hy with hg
      · simp only [support_pure, Set.mem_singleton_iff] at hy
        subst hy
        simp [ValidWotsPrefixAux, hg]
      · simp only [support_map, Set.mem_image] at hy
        obtain ⟨tl, htl, rfl⟩ := hy
        simp only [ValidWotsPrefixAux, hg, Bool.false_eq_true, ↓reduceIte]
        exact mem_support_sampleWotsPrefixAux rem tl htl

theorem ValidWotsPrefixAux.length_le :
    ∀ {rem : Nat} {ys : List (BitVec 256)}, ValidWotsPrefixAux rem ys → ys.length ≤ rem
  | 0, ys, h => by subst h; simp
  | rem + 1, [], h => False.elim h
  | rem + 1, y :: ys, h => by
      dsimp only [ValidWotsPrefixAux] at h
      split_ifs at h with hg
      · subst h; simp
      · have ih := ValidWotsPrefixAux.length_le h
        simp only [List.length_cons]; omega

theorem ValidWotsPrefixAux.ne_nil :
    ∀ {rem : Nat} {ys : List (BitVec 256)}, 0 < rem → ValidWotsPrefixAux rem ys → ys ≠ []
  | 0, _, hpos, _ => by omega
  | _ + 1, [], _, h => False.elim h
  | _ + 1, _ :: _, _, _ => List.cons_ne_nil _ _

theorem ValidWotsPrefixAux.good_implies_last :
    ∀ {rem : Nat} {ys : List (BitVec 256)}, ValidWotsPrefixAux rem ys →
      ∀ {k : Nat} {y : BitVec 256}, ys[k]? = some y → wotsDigestGood y = true →
        k + 1 = ys.length ∧ wotsAcceptOfPrefix ys = some (BitVec.ofNat 24 k, y)
  | 0, ys, h, k, y, hk, _ => by subst h; simp at hk
  | rem + 1, [], h, _, _, _, _ => False.elim h
  | rem + 1, a :: tl, h, 0, y, hk, hg => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      dsimp only [ValidWotsPrefixAux] at h
      rw [if_pos hg] at h
      subst h
      simp [wotsAcceptOfPrefix, hg]
  | rem + 1, a :: tl, h, k + 1, y, hk, hg => by
      simp only [List.getElem?_cons_succ] at hk
      dsimp only [ValidWotsPrefixAux] at h
      split_ifs at h with hga
      · subst h; simp at hk
      · have ⟨hlen, hacc⟩ := ValidWotsPrefixAux.good_implies_last h hk hg
        have htl_ne : tl ≠ [] := by intro he; rw [he] at hk; simp at hk
        refine ⟨by simp [hlen], ?_⟩
        unfold wotsAcceptOfPrefix at hacc ⊢
        rw [List.getLast?_cons_of_ne_nil htl_ne]
        cases hlast : tl.getLast? with
        | none => rw [hlast] at hacc; simp at hacc
        | some d =>
            rw [hlast] at hacc; dsimp only at hacc
            split_ifs at hacc with hgd
            · simp only [Option.some.injEq, Prod.mk.injEq] at hacc
              rcases hacc with ⟨hctr, rfl⟩
              dsimp only
              rw [if_pos hgd]
              have hlen_sub : (a :: tl).length - 1 = k + 1 := by simp [hlen]
              rw [hlen_sub]

noncomputable def wotsIdList : List W3WotsId :=
  (Finset.univ : Finset W3WotsId).toList

theorem wotsIdList_nodup : wotsIdList.Nodup :=
  Finset.nodup_toList _

theorem mem_wotsIdList (w : W3WotsId) : w ∈ wotsIdList := mem_univ_toList w

noncomputable def sampleWotsTableAux : List W3WotsId → ProbComp (W3WotsId → List (BitVec 256))
  | [] => pure (fun _ => [])
  | w :: ws => do
      let ys ← sampleWotsPrefix
      let rest ← sampleWotsTableAux ws
      pure (Function.update rest w ys)

noncomputable def sampleWotsTable : ProbComp (W3WotsId → List (BitVec 256)) :=
  sampleWotsTableAux wotsIdList

theorem mem_support_sampleWotsTableAux :
    ∀ (ws : List W3WotsId) (wp : W3WotsId → List (BitVec 256)),
      wp ∈ support (sampleWotsTableAux ws) → ∀ w ∈ ws, ValidWotsPrefix (wp w)
  | [], wp, _, w, hw => by simp at hw
  | u :: ws, wp, h, w, hw => by
      simp only [sampleWotsTableAux, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨ys, hys, rest, hrest, rfl⟩ := h
      by_cases heq : w = u
      · subst heq
        simpa [Function.update] using mem_support_sampleWotsPrefixAux T_WOTS ys hys
      · simp only [List.mem_cons] at hw
        rcases hw with rfl | hmem
        · exact absurd rfl heq
        · simpa [Function.update, heq] using mem_support_sampleWotsTableAux ws rest hrest w hmem

theorem mem_support_sampleWotsTable {wp : W3WotsId → List (BitVec 256)}
    (h : wp ∈ support sampleWotsTable) (w : W3WotsId) : ValidWotsPrefix (wp w) :=
  mem_support_sampleWotsTableAux wotsIdList wp h w (mem_wotsIdList w)

noncomputable def w3RestLaw : ProbComp W3AuxRest := do
  let hi ← ($ᵗ (W3PublicSite → BitVec 128) : ProbComp (W3PublicSite → BitVec 128))
  let wp ← sampleWotsTable
  pure (hi, wp)

set_option linter.constructorNameAsVariable false in
theorem mem_support_w3RestLaw {rest : W3AuxRest} (h : rest ∈ support w3RestLaw) (w : W3WotsId) :
    ValidWotsPrefix (rest.2 w) := by
  simp only [w3RestLaw, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨_, _, wp, hwp, rfl⟩ := h
  exact mem_support_sampleWotsTable hwp w

def wotsTargetOfPrefix (ys : List (BitVec 256)) : BitVec 128 :=
  match wotsAcceptOfPrefix ys with
  | some (_, dig) => (digestCProjOfSplit w3SplitDigestC).proj dig
  | none => 0#128

def w3MkEnv (t : DigestTape) (rest : W3AuxRest) : BlindConfig.AuxEnv w3Config where
  hi := rest.1
  wotsPrefix := rest.2
  wotsTarget := fun wid => wotsTargetOfPrefix (rest.2 wid)
  tape := t

theorem w3MkEnv_tape (t : DigestTape) (rest : W3AuxRest) :
    (w3MkEnv t rest).tape = t := rfl

/-! ### 2. Topological Order, Planted Cache & Exact Pre-Planting Equality -/

@[simp] theorem trunc128_combine128 (lo hi : BitVec 128) :
    trunc128 (BlindConfig.combine128 lo hi) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi128
  simp only [trunc128, BlindConfig.combine128, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append]
  simp [hi128]

@[simp] theorem splitPrf2_combine128 (lo hi : BitVec 128) :
    splitPrf2 (BlindConfig.combine128 lo hi) = (lo, hi) := by
  apply Prod.ext
  · exact trunc128_combine128 lo hi
  · apply BitVec.eq_of_getLsbD_eq; intro i hi128
    simp only [splitPrf2, BlindConfig.combine128, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
      BitVec.getLsbD_append]
    have h1 : ¬ (128 + i < 128) := by omega
    have h2 : 128 + i - 128 = i := by omega
    simp [hi128, h1, h2]

theorem siteRank_lt_93 (v : W3PublicSite) : siteRank v < 93 := by
  cases v with
  | cpChain _ _ st => simp [siteRank]; omega
  | cpNode _ lvl _ => simp [siteRank]; omega
  | chain _ _ st => simp [siteRank]; omega
  | wotsPk _ => simp [siteRank]
  | xmssNode l _ lvl _ =>
      have hl : layerHeight l ≤ 9 := by fin_cases l <;> decide
      have hlv := lvl.isLt
      simp only [siteRank]; omega

noncomputable def secretOrd : List W3SecretPair :=
  (Finset.univ : Finset W3SecretPair).toList

theorem secretOrd_nodup : secretOrd.Nodup := Finset.nodup_toList _
theorem mem_secretOrd (sp : W3SecretPair) : sp ∈ secretOrd := mem_univ_toList sp

noncomputable def rankShell (r : Nat) : List W3PublicSite :=
  ((Finset.univ : Finset W3PublicSite).filter (fun v => siteRank v = r)).toList

theorem mem_rankShell_iff {r : Nat} {v : W3PublicSite} : v ∈ rankShell r ↔ siteRank v = r := by
  simp [rankShell]

noncomputable def siteOrd : List W3PublicSite :=
  (List.range 93).flatMap rankShell

theorem mem_siteOrd (v : W3PublicSite) : v ∈ siteOrd := by
  simp only [siteOrd, List.mem_flatMap, List.mem_range, mem_rankShell_iff]
  exact ⟨siteRank v, siteRank_lt_93 v, rfl⟩

theorem siteOrd_nodup : siteOrd.Nodup := by
  unfold siteOrd
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => Finset.nodup_toList _, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := 93))
  intro r₁ r₂ _ _ hne v hv₁ hv₂
  rw [mem_rankShell_iff] at hv₁ hv₂
  exact hne (hv₁.symm.trans hv₂)

/-- `siteOrd` is monotonically non-decreasing in `siteRank`. -/
theorem siteRank_le_of_split {v u : W3PublicSite} {pre suf : List W3PublicSite}
    (h : siteOrd = pre ++ v :: suf) (hu : u ∈ v :: suf) :
    siteRank v ≤ siteRank u := by
  have hpair : ∀ (rs : List Nat), rs.Pairwise (· < ·) →
      (rs.flatMap rankShell).Pairwise (fun a b => siteRank a ≤ siteRank b) := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons r rs ih =>
        rw [List.pairwise_cons] at hrs
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨?_, ih hrs.2, ?_⟩
        · refine List.pairwise_iff_forall_sublist.mpr fun {a b} hsub => ?_
          have ha := mem_rankShell_iff.mp (hsub.subset (show a ∈ [a, b] by simp))
          have hb := mem_rankShell_iff.mp (hsub.subset (show b ∈ [a, b] by simp))
          omega
        · intro a ha b hb
          rw [mem_rankShell_iff] at ha
          rw [List.mem_flatMap] at hb
          obtain ⟨r', hr', hb'⟩ := hb
          rw [mem_rankShell_iff] at hb'
          have hlt := hrs.1 r' hr'
          omega
  have hp := hpair (List.range 93) (List.pairwise_lt_range (n := 93))
  change siteOrd.Pairwise (fun a b => siteRank a ≤ siteRank b) at hp
  rw [h, List.pairwise_append] at hp
  have hp2 := hp.2.1
  rw [List.pairwise_cons] at hp2
  simp only [List.mem_cons] at hu
  rcases hu with rfl | hus
  · exact le_rfl
  · exact hp2.1 u hus

/-- Generic lookup lemma for `cacheOfTable`. -/
theorem cacheOfTable_apply_of_mem {D : Type} (mkQ : D → (D → BitVec 256) → Query)
    (f : D → BitVec 256) (hdisj : ∀ d₁ d₂, d₁ ≠ d₂ → mkQ d₁ f ≠ mkQ d₂ f) :
    ∀ (ord : List D) (σ : QueryCache HashSpec), ord.Nodup →
      ∀ {d : D}, d ∈ ord → cacheOfTable mkQ f ord σ (mkQ d f) = some (f d)
  | [], _, _, d, hd => by simp at hd
  | a :: ds, σ, hnd, d, hd => by
      rw [List.nodup_cons] at hnd
      simp only [cacheOfTable]
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hmem
      · have hnot : ∀ x ∈ ds, mkQ d f ≠ mkQ x f := fun x hx =>
          hdisj d x (fun heq => hnd.1 (heq ▸ hx))
        have hkeep : ∀ (l : List D) (τ : QueryCache HashSpec),
            (∀ x ∈ l, mkQ d f ≠ mkQ x f) → cacheOfTable mkQ f l τ (mkQ d f) = τ (mkQ d f) := by
          intro l
          induction l with
          | nil => intro _ _; rfl
          | cons b bs ih =>
              intro τ hne
              simp only [cacheOfTable]
              rw [ih _ (fun x hx => hne x (List.mem_cons_of_mem b hx))]
              exact QueryCache.cacheQuery_of_ne _ _ (hne b (List.mem_cons_self ..))
        rw [hkeep ds _ hnot, QueryCache.cacheQuery_self]
      · exact cacheOfTable_apply_of_mem mkQ f hdisj ds _ hnd.2 hmem

theorem cacheOfTable_apply_of_not_mem {D : Type} (mkQ : D → (D → BitVec 256) → Query)
    (f : D → BitVec 256) :
    ∀ (ord : List D) (σ : QueryCache HashSpec) {q : Query},
      (∀ d ∈ ord, q ≠ mkQ d f) → cacheOfTable mkQ f ord σ q = σ q
  | [], σ, _, _ => rfl
  | a :: ds, σ, q, hq => by
      simp only [cacheOfTable]
      rw [cacheOfTable_apply_of_not_mem mkQ f ds _ (fun d hd => hq d (List.mem_cons_of_mem a hd))]
      exact QueryCache.cacheQuery_of_ne _ _ (hq a (List.mem_cons_self ..))

theorem cacheOfTable_some_cases {D : Type} (mkQ : D → (D → BitVec 256) → Query)
    (f : D → BitVec 256) :
    ∀ (ord : List D) (σ : QueryCache HashSpec) {q : Query} {y : BitVec 256},
      cacheOfTable mkQ f ord σ q = some y →
      (∃ d ∈ ord, q = mkQ d f ∧ y = f d) ∨ σ q = some y
  | [], σ, _, _, h => Or.inr h
  | a :: ds, σ, q, y, h => by
      simp only [cacheOfTable] at h
      rcases cacheOfTable_some_cases mkQ f ds (σ.cacheQuery (mkQ a f) (f a)) h with
        ⟨d, hd, hq, hy⟩ | hbase
      · exact Or.inl ⟨d, List.mem_cons_of_mem a hd, hq, hy⟩
      · by_cases heq : q = mkQ a f
        · subst heq
          rw [QueryCache.cacheQuery_self, Option.some.injEq] at hbase
          exact Or.inl ⟨a, List.mem_cons_self .., rfl, hbase.symm⟩
        · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hbase
          exact Or.inr hbase

/-- Insert one WOTS+C grinding prefix `ys` starting at counter `ctr` into cache `σ`. -/
def insertWotsPrefix (wid : W3WotsId) (msgRoot : Bytes 16) :
    Nat → List (BitVec 256) → QueryCache HashSpec → QueryCache HashSpec
  | _, [], σ => σ
  | ctr, y :: ys, σ =>
      insertWotsPrefix wid msgRoot (ctr + 1) ys
        (σ.cacheQuery (w3QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) y)

theorem insertWotsPrefix_apply_of_getElem? (wid : W3WotsId) (msgRoot : Bytes 16) :
    ∀ (ctr : Nat) (ys : List (BitVec 256)) (σ : QueryCache HashSpec),
      ctr + ys.length ≤ T_WOTS →
      ∀ {k : Nat} {y : BitVec 256}, ys[k]? = some y →
        insertWotsPrefix wid msgRoot ctr ys σ (w3QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + k))) =
          some y
  | _, [], _, _, _, _, hk => by simp at hk
  | ctr, a :: ys, σ, hlen, 0, y, hk => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp only [insertWotsPrefix, Nat.add_zero]
      have hkeep : ∀ (c' : Nat) (l : List (BitVec 256)) (τ : QueryCache HashSpec),
          ctr < c' → c' + l.length ≤ T_WOTS →
          insertWotsPrefix wid msgRoot c' l τ (w3QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) =
            τ (w3QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) := by
        intro c' l
        induction l generalizing c' with
        | nil => intro _ _ _; rfl
        | cons b bs ih =>
            intro τ hlt hbd
            simp only [insertWotsPrefix]
            rw [ih (c' + 1) _ (by omega) (by simp only [List.length_cons] at hbd; omega)]
            refine QueryCache.cacheQuery_of_ne _ _ ?_
            intro heq
            have hctr := (w3QDigestC_inj.mp heq).2.2
            have h1 : ctr < 2 ^ 24 := by unfold T_WOTS at hbd; omega
            have h2 : c' < 2 ^ 24 := by unfold T_WOTS at hbd; omega
            have h3 := congrArg BitVec.toNat hctr
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h3
            omega
      rw [hkeep (ctr + 1) ys _ (by omega) (by simp only [List.length_cons] at hlen; omega),
        QueryCache.cacheQuery_self]
  | ctr, a :: ys, σ, hlen, k + 1, y, hk => by
      simp only [List.getElem?_cons_succ] at hk
      simp only [insertWotsPrefix]
      rw [show ctr + (k + 1) = (ctr + 1) + k by omega]
      exact insertWotsPrefix_apply_of_getElem? wid msgRoot (ctr + 1) ys _
        (by simp only [List.length_cons] at hlen; omega) hk

theorem insertWotsPrefix_apply_of_ne (wid : W3WotsId) (msgRoot : Bytes 16) :
    ∀ (ctr : Nat) (ys : List (BitVec 256)) (σ : QueryCache HashSpec) {q : Query},
      (∀ k < ys.length, q ≠ w3QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + k))) →
      insertWotsPrefix wid msgRoot ctr ys σ q = σ q
  | _, [], σ, _, _ => rfl
  | ctr, a :: ys, σ, q, hne => by
      simp only [insertWotsPrefix]
      rw [insertWotsPrefix_apply_of_ne wid msgRoot (ctr + 1) ys _
        (fun k hk => by
          rw [show ctr + 1 + k = ctr + (k + 1) by omega]
          exact hne (k + 1) (by simp only [List.length_cons]; omega))]
      exact QueryCache.cacheQuery_of_ne σ a
        (by simpa using hne 0 (by simp))

theorem insertWotsPrefix_some_cases (wid : W3WotsId) (msgRoot : Bytes 16) :
    ∀ (ctr : Nat) (ys : List (BitVec 256)) (σ : QueryCache HashSpec) {q : Query} {y : BitVec 256},
      insertWotsPrefix wid msgRoot ctr ys σ q = some y →
      (∃ k, ys[k]? = some y ∧ q = w3QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + k))) ∨ σ q = some y
  | _, [], σ, _, _, h => Or.inr h
  | ctr, a :: ys, σ, q, y, h => by
      simp only [insertWotsPrefix] at h
      rcases insertWotsPrefix_some_cases wid msgRoot (ctr + 1) ys _ h with
        ⟨k, hk, hq⟩ | hbase
      · exact Or.inl ⟨k + 1, by simpa using hk, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hq⟩
      · by_cases heq : q = w3QDigestC wid msgRoot (BitVec.ofNat 24 ctr)
        · subst heq
          rw [QueryCache.cacheQuery_self, Option.some.injEq] at hbase
          exact Or.inl ⟨0, by simp [hbase]⟩
        · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hbase
          exact Or.inr hbase

/-- Insert WOTS+C grinding prefixes for a list of WOTS instances into cache `σ`. -/
def insertWotsTable (g : Table W3Source) (wp : W3WotsId → List (BitVec 256)) :
    List W3WotsId → QueryCache HashSpec → QueryCache HashSpec
  | [], σ => σ
  | w :: ws, σ =>
      insertWotsTable g wp ws (insertWotsPrefix w (g (w3ChildRoot w)) 0 (wp w) σ)

theorem insertWotsTable_apply_of_not_mem (g : Table W3Source) (wp : W3WotsId → List (BitVec 256)) :
    ∀ (ws : List W3WotsId) (σ : QueryCache HashSpec) {q : Query},
      (∀ w ∈ ws, ∀ m c, q ≠ w3QDigestC w m c) →
      insertWotsTable g wp ws σ q = σ q
  | [], σ, _, _ => rfl
  | w :: ws, σ, q, hne => by
      simp only [insertWotsTable]
      rw [insertWotsTable_apply_of_not_mem g wp ws _ (fun w' hw' => hne w' (List.mem_cons_of_mem w hw'))]
      exact insertWotsPrefix_apply_of_ne w (g (w3ChildRoot w)) 0 (wp w) σ
        (fun k _ => hne w (List.mem_cons_self ..) _ _)

theorem insertWotsTable_apply_of_mem (g : Table W3Source) (wp : W3WotsId → List (BitVec 256)) :
    ∀ (ws : List W3WotsId) (σ : QueryCache HashSpec), ws.Nodup →
      ∀ {wid : W3WotsId}, wid ∈ ws → (wp wid).length ≤ T_WOTS →
        ∀ {k : Nat} {y : BitVec 256}, (wp wid)[k]? = some y →
          insertWotsTable g wp ws σ (w3QDigestC wid (g (w3ChildRoot wid)) (BitVec.ofNat 24 k)) =
            some y
  | [], _, _, _, hmem, _, _, _, _ => by simp at hmem
  | w :: ws, σ, hnd, wid, hmem, hlen, k, y, hk => by
      rw [List.nodup_cons] at hnd
      simp only [insertWotsTable]
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · rw [insertWotsTable_apply_of_not_mem g wp ws _ (fun w' hw' m c heq =>
            hnd.1 (by have h := (w3QDigestC_inj.mp heq).1; subst h; exact hw'))]
        have h0 := insertWotsPrefix_apply_of_getElem? wid (g (w3ChildRoot wid)) 0 (wp wid) σ
          (by rw [Nat.zero_add]; exact hlen) hk
        exact cache_eq_of_arg _ (fun n => w3QDigestC wid (g (w3ChildRoot wid)) (BitVec.ofNat 24 n))
          (Nat.zero_add k).symm h0
      · exact insertWotsTable_apply_of_mem g wp ws _ hnd.2 htail hlen hk

theorem insertWotsTable_some_cases (g : Table W3Source) (wp : W3WotsId → List (BitVec 256)) :
    ∀ (ws : List W3WotsId) (σ : QueryCache HashSpec) {q : Query} {y : BitVec 256},
      insertWotsTable g wp ws σ q = some y →
      (∃ wid ∈ ws, ∃ k, (wp wid)[k]? = some y ∧
        q = w3QDigestC wid (g (w3ChildRoot wid)) (BitVec.ofNat 24 k)) ∨ σ q = some y
  | [], σ, _, _, h => Or.inr h
  | w :: ws, σ, q, y, h => by
      simp only [insertWotsTable] at h
      rcases insertWotsTable_some_cases g wp ws _ h with ⟨wid, hwid, k, hk, hq⟩ | hbase
      · exact Or.inl ⟨wid, List.mem_cons_of_mem w hwid, k, hk, hq⟩
      · rcases insertWotsPrefix_some_cases w (g (w3ChildRoot w)) 0 (wp w) σ hbase with
          ⟨k, hk, hq⟩ | hσ
        · exact Or.inl ⟨w, List.mem_cons_self .., k, hk, by simpa using hq⟩
        · exact Or.inr hσ

def mkSecretQ (sk : SecretKey) (sp : W3SecretPair) (_ : W3SecretPair → BitVec 256) : Query :=
  w3QSecret sk sp

def mkSiteQ (gSec : W3SecretPair × Bool → BitVec 128) (v : W3PublicSite)
    (fSite : W3PublicSite → BitVec 256) : Query :=
  w3QSite v ((w3Parents v).map fun u =>
    match u with
    | .inl sb => gSec sb
    | .inr w => trunc128 (fSite w))

theorem mkSiteQ_eq_w3QSite (g : Table W3Source) (hi : W3PublicSite → BitVec 128)
    (v : W3PublicSite) :
    mkSiteQ (fun sb => g (.inl sb)) v (fun w => BlindConfig.combine128 (g (.inr w)) (hi w)) =
      w3QSite v ((w3Parents v).map g) := by
  unfold mkSiteQ
  congr 1
  refine List.map_congr_left fun u _ => ?_
  cases u with
  | inl sb => rfl
  | inr w => exact trunc128_combine128 (g (.inr w)) (hi w)

/-- Pre-planted cache containing all secret PRF2 queries, all public circuit queries, and all
WOTS+C grinding prefix queries. -/
noncomputable def plantedSecretCache (sk : SecretKey) (g : Table W3Source) : QueryCache HashSpec :=
  cacheOfTable (mkSecretQ sk)
    (fun sp => BlindConfig.combine128 (g (.inl (sp, false))) (g (.inl (sp, true))))
    secretOrd ∅

noncomputable def plantedSiteCache (sk : SecretKey) (g : Table W3Source)
    (hi : W3PublicSite → BitVec 128) : QueryCache HashSpec :=
  cacheOfTable (mkSiteQ (fun sb => g (.inl sb)))
    (fun v => BlindConfig.combine128 (g (.inr v)) (hi v))
    siteOrd (plantedSecretCache sk g)

noncomputable def plantedCache (sk : SecretKey) (g : Table W3Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256)) : QueryCache HashSpec :=
  insertWotsTable g wp wotsIdList (plantedSiteCache sk g hi)

theorem w3QSecret_ne_w3QSite (sk : SecretKey) (sp : W3SecretPair) (v : W3PublicSite)
    (xs : List (Bytes 16)) : w3QSecret sk sp ≠ w3QSite v xs := by
  intro h
  have hd := congrArg w3DomainOf h
  simp at hd

theorem w3QSecret_ne_w3QDigestC (sk : SecretKey) (sp : W3SecretPair) (wid : W3WotsId)
    (m : Bytes 16) (c : Bytes 3) : w3QSecret sk sp ≠ w3QDigestC wid m c := by
  intro h
  have hd := congrArg w3DomainOf h
  simp at hd

theorem w3QSite_ne_w3QDigestC (v : W3PublicSite) (xs : List (Bytes 16)) (wid : W3WotsId)
    (m : Bytes 16) (c : Bytes 3) : w3QSite v xs ≠ w3QDigestC wid m c := by
  intro h
  have hd := congrArg w3DomainOf h
  simp at hd

theorem plantedCache_secret (sk : SecretKey) (g : Table W3Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256)) (sp : W3SecretPair) :
    plantedCache sk g hi wp (w3QSecret sk sp) =
      some (BlindConfig.combine128 (g (.inl (sp, false))) (g (.inl (sp, true)))) := by
  unfold plantedCache plantedSiteCache plantedSecretCache
  rw [insertWotsTable_apply_of_not_mem g wp wotsIdList _ (fun w _ m c => w3QSecret_ne_w3QDigestC sk sp w m c)]
  rw [cacheOfTable_apply_of_not_mem _ _ siteOrd _ (fun v _ => by
    rw [mkSiteQ_eq_w3QSite]; exact w3QSecret_ne_w3QSite sk sp v _)]
  exact cacheOfTable_apply_of_mem (mkSecretQ sk) _
    (fun s₁ s₂ hne heq => hne (w3QSecret_inj.mp heq).2) secretOrd ∅ secretOrd_nodup (mem_secretOrd sp)

theorem plantedCache_site (sk : SecretKey) (g : Table W3Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256)) (v : W3PublicSite) :
    plantedCache sk g hi wp (w3QSite v ((w3Parents v).map g)) =
      some (BlindConfig.combine128 (g (.inr v)) (hi v)) := by
  unfold plantedCache plantedSiteCache
  rw [insertWotsTable_apply_of_not_mem g wp wotsIdList _ (fun w _ m c => w3QSite_ne_w3QDigestC v _ w m c)]
  rw [← mkSiteQ_eq_w3QSite g hi v]
  exact cacheOfTable_apply_of_mem (mkSiteQ (fun sb => g (.inl sb))) _
    (fun v₁ v₂ hne heq => hne (w3QSite_site_eq heq)) siteOrd _ siteOrd_nodup (mem_siteOrd v)

theorem plantedCache_digestC (sk : SecretKey) (g : Table W3Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (wid : W3WotsId) (hlen : (wp wid).length ≤ T_WOTS) {k : Nat} {y : BitVec 256}
    (hk : (wp wid)[k]? = some y) :
    plantedCache sk g hi wp (w3QDigestC wid (g (w3ChildRoot wid)) (BitVec.ofNat 24 k)) = some y :=
  insertWotsTable_apply_of_mem g wp wotsIdList (plantedSiteCache sk g hi) wotsIdList_nodup
    (mem_wotsIdList wid) hlen hk

/-- Exact characterization of every entry in `plantedCache`. -/
theorem plantedCache_some_cases {sk : SecretKey} {g : Table W3Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)}
    {q : Query} {y : BitVec 256}
    (h : plantedCache sk g hi wp q = some y) :
    (∃ sp : W3SecretPair,
      q = w3QSecret sk sp ∧
      y = BlindConfig.combine128 (g (.inl (sp, false))) (g (.inl (sp, true)))) ∨
    (∃ v : W3PublicSite,
      q = w3QSite v ((w3Parents v).map g) ∧
      y = BlindConfig.combine128 (g (.inr v)) (hi v)) ∨
    (∃ wid : W3WotsId, ∃ k : Nat,
      (wp wid)[k]? = some y ∧
      q = w3QDigestC wid (g (w3ChildRoot wid)) (BitVec.ofNat 24 k)) := by
  unfold plantedCache plantedSiteCache plantedSecretCache at h
  rcases insertWotsTable_some_cases g wp wotsIdList _ h with ⟨wid, _, k, hk, hq⟩ | hsite
  · exact Or.inr (Or.inr ⟨wid, k, hk, hq⟩)
  · rcases cacheOfTable_some_cases _ _ siteOrd _ hsite with ⟨v, _, hq, hy⟩ | hsec
    · rw [mkSiteQ_eq_w3QSite] at hq
      exact Or.inr (Or.inl ⟨v, hq, hy⟩)
    · rcases cacheOfTable_some_cases _ _ secretOrd ∅ hsec with ⟨sp, _, hq, hy⟩ | hempty
      · exact Or.inl ⟨sp, hq, hy⟩
      · simp at hempty

/-! #### Exact Pre-Planting Equivalence (`evalSPMF_planted_eq_empty`) -/

private theorem preplant_wotsPrefix_eq {α : Type} (p : OracleComp World α)
    (wid : W3WotsId) (msgRoot : Bytes 16) :
    ∀ (rem ctr : Nat) (σ : QueryCache HashSpec),
      (∀ k < rem, σ (w3QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + k))) = none) →
      ctr + rem ≤ T_WOTS →
      𝒮[sampleWotsPrefixAux rem >>= fun ys =>
          Prod.fst <$> (simulateQ worldOracle p).run (insertWotsPrefix wid msgRoot ctr ys σ)] =
      𝒮[Prod.fst <$> (simulateQ worldOracle p).run σ]
  | 0, _, σ, _, _ => by simp [sampleWotsPrefixAux, insertWotsPrefix]
  | rem + 1, ctr, σ, hfresh, hbd => by
      simp only [sampleWotsPrefixAux, bind_assoc]
      have hbranch : ∀ y : BitVec 256,
          𝒮[(if wotsDigestGood y then pure [y] else (y :: ·) <$> sampleWotsPrefixAux rem) >>=
              fun ys => Prod.fst <$> (simulateQ worldOracle p).run (insertWotsPrefix wid msgRoot ctr ys σ)] =
          𝒮[Prod.fst <$> (simulateQ worldOracle p).run
              (σ.cacheQuery (w3QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) y)] := by
        intro y
        split_ifs with hg
        · simp [insertWotsPrefix]
        · rw [bind_map_left]
          have hfresh' : ∀ k < rem,
              (σ.cacheQuery (w3QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) y)
                (w3QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + 1 + k))) = none := by
            intro k hk
            have hne : w3QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + 1 + k)) ≠
                w3QDigestC wid msgRoot (BitVec.ofNat 24 ctr) := by
              intro heq
              have hctr := (w3QDigestC_inj.mp heq).2.2
              have h1 : ctr + 1 + k < 2 ^ 24 := by unfold T_WOTS at hbd; omega
              have h2 : ctr < 2 ^ 24 := by unfold T_WOTS at hbd; omega
              have h3 := congrArg BitVec.toNat hctr
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h3
              omega
            rw [QueryCache.cacheQuery_of_ne σ y hne, show ctr + 1 + k = ctr + (k + 1) by omega]
            exact hfresh (k + 1) (by omega)
          simpa only [Function.comp_def, insertWotsPrefix] using
            preplant_wotsPrefix_eq p wid msgRoot rem (ctr + 1)
              (σ.cacheQuery (w3QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) y)
              hfresh' (by omega)
      calc
        𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
            (if wotsDigestGood y then pure [y] else (y :: ·) <$> sampleWotsPrefixAux rem) >>=
              fun ys => Prod.fst <$> (simulateQ worldOracle p).run
                (insertWotsPrefix wid msgRoot ctr ys σ)]
            = 𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
                Prod.fst <$> (simulateQ worldOracle p).run
                  (σ.cacheQuery (w3QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) y)] :=
              evalSPMF_bind_congr _ _ _ hbranch
        _ = 𝒮[Prod.fst <$> (simulateQ worldOracle p).run σ] :=
            preplant_one_query p σ (w3QDigestC wid msgRoot (BitVec.ofNat 24 ctr))
              (by simpa using hfresh 0 (by omega))

private theorem insertWotsTable_congr (g : Table W3Source)
    {wp₁ wp₂ : W3WotsId → List (BitVec 256)} :
    ∀ (ws : List W3WotsId) (σ : QueryCache HashSpec),
      (∀ w ∈ ws, wp₁ w = wp₂ w) →
      insertWotsTable g wp₁ ws σ = insertWotsTable g wp₂ ws σ
  | [], _, _ => rfl
  | w :: ws, σ, h => by
      simp only [insertWotsTable, h w (List.mem_cons_self ..)]
      exact insertWotsTable_congr g ws _ (fun w' hw' => h w' (List.mem_cons_of_mem w hw'))

private theorem preplant_wotsTable_eq {α : Type} (p : OracleComp World α) (g : Table W3Source) :
    ∀ (ws : List W3WotsId) (σ : QueryCache HashSpec), ws.Nodup →
      (∀ w ∈ ws, ∀ m c, σ (w3QDigestC w m c) = none) →
      𝒮[sampleWotsTableAux ws >>= fun wp =>
          Prod.fst <$> (simulateQ worldOracle p).run (insertWotsTable g wp ws σ)] =
      𝒮[Prod.fst <$> (simulateQ worldOracle p).run σ]
  | [], σ, _, _ => by simp [sampleWotsTableAux, insertWotsTable]
  | w :: ws, σ, hnd, hfresh => by
      rw [List.nodup_cons] at hnd
      simp only [sampleWotsTableAux, bind_assoc, pure_bind]
      have hinner : ∀ ys : List (BitVec 256),
          𝒮[sampleWotsTableAux ws >>= fun rest =>
              Prod.fst <$> (simulateQ worldOracle p).run
                (insertWotsTable g (Function.update rest w ys) (w :: ws) σ)] =
          𝒮[Prod.fst <$> (simulateQ worldOracle p).run
              (insertWotsPrefix w (g (w3ChildRoot w)) 0 ys σ)] := by
        intro ys
        have heq_tbl : ∀ rest : W3WotsId → List (BitVec 256),
            insertWotsTable g (Function.update rest w ys) (w :: ws) σ =
              insertWotsTable g rest ws (insertWotsPrefix w (g (w3ChildRoot w)) 0 ys σ) := by
          intro rest
          simp only [insertWotsTable, Function.update_self]
          exact insertWotsTable_congr g ws _ fun w' hw' =>
            Function.update_of_ne (fun h => hnd.1 (by subst h; exact hw')) _ _
        simp_rw [heq_tbl]
        refine preplant_wotsTable_eq p g ws _ hnd.2 fun w' hw' m c => ?_
        rw [insertWotsPrefix_apply_of_ne w (g (w3ChildRoot w)) 0 ys σ
          (fun k _ heq => hnd.1 ((w3QDigestC_inj.mp heq).1 ▸ hw'))]
        exact hfresh w' (List.mem_cons_of_mem w hw') m c
      calc
        𝒮[sampleWotsPrefix >>= fun ys =>
            sampleWotsTableAux ws >>= fun rest =>
              Prod.fst <$> (simulateQ worldOracle p).run
                (insertWotsTable g (Function.update rest w ys) (w :: ws) σ)]
            = 𝒮[sampleWotsPrefix >>= fun ys =>
                Prod.fst <$> (simulateQ worldOracle p).run
                  (insertWotsPrefix w (g (w3ChildRoot w)) 0 ys σ)] :=
              evalSPMF_bind_congr _ _ _ hinner
        _ = 𝒮[Prod.fst <$> (simulateQ worldOracle p).run σ] :=
            preplant_wotsPrefix_eq p w (g (w3ChildRoot w)) T_WOTS 0 σ
              (fun k _ => hfresh w (List.mem_cons_self ..) _ _) (by omega)

/-- Equivalence splitting `Table W3Source` into secret-pair `(lo, hi)` tables and site table. -/
def splitW3TableEquiv :
    Table W3Source ≃ ((W3SecretPair → BitVec 128) × (W3SecretPair → BitVec 128)) × (W3PublicSite → BitVec 128) where
  toFun g := ((fun sp => g (.inl (sp, false)), fun sp => g (.inl (sp, true))), fun v => g (.inr v))
  invFun p
    | .inl (sp, false) => p.1.1 sp
    | .inl (sp, true) => p.1.2 sp
    | .inr v => p.2 v
  left_inv g := by
    funext u
    rcases u with ⟨sp, b⟩ | v
    · cases b <;> rfl
    · rfl
  right_inv p := by
    rcases p with ⟨⟨lo, hi⟩, s⟩
    rfl

theorem evalSPMF_planted_eq_empty {α : Type} (sk : SecretKey) (p : OracleComp World α) :
    𝒮[do
        let rest ← w3RestLaw
        let g ← ($ᵗ Table W3Source : ProbComp (Table W3Source))
        Prod.fst <$> (simulateQ worldOracle p).run (plantedCache sk g rest.1 rest.2)] =
    𝒮[Prod.fst <$> (simulateQ worldOracle p).run ∅] := by
  -- Step 1: peel off `wp ← sampleWotsTable` using `preplant_wotsTable_eq`.
  have h1 :
      𝒮[do
          let rest ← w3RestLaw
          let g ← ($ᵗ Table W3Source : ProbComp (Table W3Source))
          Prod.fst <$> (simulateQ worldOracle p).run (plantedCache sk g rest.1 rest.2)] =
      𝒮[do
          let hi ← ($ᵗ (W3PublicSite → BitVec 128) : ProbComp (W3PublicSite → BitVec 128))
          let g ← ($ᵗ Table W3Source : ProbComp (Table W3Source))
          Prod.fst <$> (simulateQ worldOracle p).run (plantedSiteCache sk g hi)] := by
    unfold w3RestLaw plantedCache
    simp only [bind_assoc, pure_bind]
    refine evalSPMF_bind_congr _ _ _ fun hi => ?_
    rw [evalSPMF_bind_bind_swap]
    refine evalSPMF_bind_congr _ _ _ fun g => ?_
    refine preplant_wotsTable_eq p g wotsIdList (plantedSiteCache sk g hi) wotsIdList_nodup ?_
    intro w _ m c
    unfold plantedSiteCache plantedSecretCache
    rw [cacheOfTable_apply_of_not_mem _ _ siteOrd _ (fun v _ => by
      rw [mkSiteQ_eq_w3QSite]; exact (w3QSite_ne_w3QDigestC v _ w m c).symm)]
    rw [cacheOfTable_apply_of_not_mem _ _ secretOrd ∅ (fun sp _ =>
      (w3QSecret_ne_w3QDigestC sk sp w m c).symm)]
    rfl
  rw [h1]
  -- Step 2: split `g : Table W3Source` into `(gSecLo, gSecHi)` and `gSite`.
  have hsplitG :
      𝒮[splitW3TableEquiv.symm <$>
          ($ᵗ (((W3SecretPair → BitVec 128) × (W3SecretPair → BitVec 128)) ×
            (W3PublicSite → BitVec 128)) : ProbComp _)] =
      𝒮[($ᵗ Table W3Source : ProbComp (Table W3Source))] :=
    evalSPMF_map_bijective_uniform_cross
      (α := ((W3SecretPair → BitVec 128) × (W3SecretPair → BitVec 128)) × (W3PublicSite → BitVec 128))
      splitW3TableEquiv.symm splitW3TableEquiv.symm.bijective
  have hprod3 :
      𝒮[do
          let sec ← ($ᵗ ((W3SecretPair → BitVec 128) × (W3SecretPair → BitVec 128)) : ProbComp _)
          let gSite ← ($ᵗ (W3PublicSite → BitVec 128) : ProbComp _)
          pure (sec, gSite)] =
      𝒮[($ᵗ (((W3SecretPair → BitVec 128) × (W3SecretPair → BitVec 128)) ×
          (W3PublicSite → BitVec 128)) : ProbComp _)] :=
    evalSPMF_prod_uniform
  have hprodSite :
      𝒮[do
          let gSite ← ($ᵗ (W3PublicSite → BitVec 128) : ProbComp _)
          let hi ← ($ᵗ (W3PublicSite → BitVec 128) : ProbComp _)
          pure (gSite, hi)] =
      𝒮[($ᵗ ((W3PublicSite → BitVec 128) × (W3PublicSite → BitVec 128)) : ProbComp _)] :=
    evalSPMF_prod_uniform
  -- Re-express Step 1's RHS via `(sec, (gSite, hi))`.
  have h2 :
      𝒮[do
          let hi ← ($ᵗ (W3PublicSite → BitVec 128) : ProbComp _)
          let g ← ($ᵗ Table W3Source : ProbComp (Table W3Source))
          Prod.fst <$> (simulateQ worldOracle p).run (plantedSiteCache sk g hi)] =
      𝒮[do
          let sec ← ($ᵗ ((W3SecretPair → BitVec 128) × (W3SecretPair → BitVec 128)) : ProbComp _)
          let fSite ← ($ᵗ (W3PublicSite → BitVec 256) : ProbComp _)
          Prod.fst <$> (simulateQ worldOracle p).run
            (cacheOfTable (mkSiteQ (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1)) fSite siteOrd
              (cacheOfTable (mkSecretQ sk) ((splitTableEquiv W3SecretPair).symm sec) secretOrd ∅))] := by
    rw [evalSPMF_bind_bind_swap]
    rw [evalSPMF_bind, ← hsplitG, ← evalSPMF_bind, bind_map_left]
    rw [evalSPMF_bind, ← hprod3, ← evalSPMF_bind]
    simp only [bind_assoc, pure_bind]
    refine evalSPMF_bind_congr _ _ _ fun sec => ?_
    have hre :
        𝒮[do
            let gSite ← ($ᵗ (W3PublicSite → BitVec 128) : ProbComp _)
            let hi ← ($ᵗ (W3PublicSite → BitVec 128) : ProbComp _)
            Prod.fst <$> (simulateQ worldOracle p).run
              (plantedSiteCache sk (splitW3TableEquiv.symm (sec, gSite)) hi)] =
        𝒮[($ᵗ ((W3PublicSite → BitVec 128) × (W3PublicSite → BitVec 128)) : ProbComp _) >>= fun sh =>
            Prod.fst <$> (simulateQ worldOracle p).run
              (cacheOfTable (mkSiteQ (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1))
                ((splitTableEquiv W3PublicSite).symm sh) siteOrd
                (cacheOfTable (mkSecretQ sk) ((splitTableEquiv W3SecretPair).symm sec) secretOrd ∅))] := by
      -- Step 2b: combine `gSite` and `hi` into `(gSite, hi)`
      have harg : ∀ (gSite hi : W3PublicSite → BitVec 128),
          plantedSiteCache sk (splitW3TableEquiv.symm (sec, gSite)) hi =
            cacheOfTable (mkSiteQ (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1))
              ((splitTableEquiv W3PublicSite).symm (gSite, hi)) siteOrd
              (cacheOfTable (mkSecretQ sk) ((splitTableEquiv W3SecretPair).symm sec) secretOrd ∅) := by
        intro gSite hi
        unfold plantedSiteCache plantedSecretCache
        have hsec_fn : (fun sp => BlindConfig.combine128
            (splitW3TableEquiv.symm (sec, gSite) (.inl (sp, false)))
            (splitW3TableEquiv.symm (sec, gSite) (.inl (sp, true)))) =
            (splitTableEquiv W3SecretPair).symm sec := by
          funext sp; rfl
        have hsite_fn : (fun v => BlindConfig.combine128
            (splitW3TableEquiv.symm (sec, gSite) (.inr v)) (hi v)) =
            (splitTableEquiv W3PublicSite).symm (gSite, hi) := by
          funext v; rfl
        have hsec_mk : (fun sb => splitW3TableEquiv.symm (sec, gSite) (.inl sb)) =
            (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1) := by
          funext ⟨sp, b⟩; cases b <;> rfl
        rw [hsec_fn, hsite_fn, hsec_mk]
      have hrewrite :
          𝒮[do
              let gSite ← ($ᵗ (W3PublicSite → BitVec 128) : ProbComp _)
              let hi ← ($ᵗ (W3PublicSite → BitVec 128) : ProbComp _)
              Prod.fst <$> (simulateQ worldOracle p).run
                (plantedSiteCache sk (splitW3TableEquiv.symm (sec, gSite)) hi)] =
          𝒮[(do
              let gSite ← ($ᵗ (W3PublicSite → BitVec 128) : ProbComp _)
              let hi ← ($ᵗ (W3PublicSite → BitVec 128) : ProbComp _)
              pure (gSite, hi)) >>= fun sh =>
              Prod.fst <$> (simulateQ worldOracle p).run
                (cacheOfTable (mkSiteQ (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1))
                  ((splitTableEquiv W3PublicSite).symm sh) siteOrd
                  (cacheOfTable (mkSecretQ sk) ((splitTableEquiv W3SecretPair).symm sec) secretOrd ∅))] := by
        simp only [bind_assoc, pure_bind]
        exact evalSPMF_bind_congr _ _ _ fun gSite => evalSPMF_bind_congr _ _ _ fun hi => by rw [harg]
      rw [hrewrite, evalSPMF_bind, hprodSite, ← evalSPMF_bind]
    rw [hre]
    exact (uniform_splitTable (D := W3PublicSite)
      (k := fun fSite => Prod.fst <$> (simulateQ worldOracle p).run
        (cacheOfTable (mkSiteQ (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1)) fSite siteOrd
          (cacheOfTable (mkSecretQ sk) ((splitTableEquiv W3SecretPair).symm sec) secretOrd ∅)))).symm
  rw [h2]
  -- Step 3: peel off `fSite` via `Circuit.preplant_table_eq` along `siteOrd`.
  have h3 :
      𝒮[do
          let sec ← ($ᵗ ((W3SecretPair → BitVec 128) × (W3SecretPair → BitVec 128)) : ProbComp _)
          let fSite ← ($ᵗ (W3PublicSite → BitVec 256) : ProbComp _)
          Prod.fst <$> (simulateQ worldOracle p).run
            (cacheOfTable (mkSiteQ (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1)) fSite siteOrd
              (cacheOfTable (mkSecretQ sk) ((splitTableEquiv W3SecretPair).symm sec) secretOrd ∅))] =
      𝒮[do
          let sec ← ($ᵗ ((W3SecretPair → BitVec 128) × (W3SecretPair → BitVec 128)) : ProbComp _)
          Prod.fst <$> (simulateQ worldOracle p).run
            (cacheOfTable (mkSecretQ sk) ((splitTableEquiv W3SecretPair).symm sec) secretOrd ∅)] := by
    refine evalSPMF_bind_congr _ _ _ fun sec => ?_
    refine preplant_table_eq p (mkSiteQ (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1))
      (fun v₁ v₂ _ _ hne heq => hne (w3QSite_site_eq heq))
      siteOrd siteOrd_nodup mem_siteOrd _ ?_ ?_
    · intro v _ fSite
      exact cacheOfTable_apply_of_not_mem (mkSecretQ sk) _ secretOrd ∅
        (fun sp _ => (w3QSecret_ne_w3QSite sk sp v _).symm)
    · intro v pre suf hsplit f₁ f₂ hag
      unfold mkSiteQ
      congr 1
      refine List.map_congr_left fun u hu => ?_
      cases u with
      | inl sb => rfl
      | inr w =>
          have hlt := siteRank_lt_of_parent hu
          have hnot : w ∉ v :: suf := fun hmem =>
            not_le_of_gt hlt (siteRank_le_of_split hsplit hmem)
          dsimp only; rw [hag w hnot]
  rw [h3]
  -- Step 4: combine `sec` into `fSec` via `uniform_splitTable` and peel off via `preplant_table_eq`.
  rw [← uniform_splitTable (D := W3SecretPair)
    (k := fun fSec => Prod.fst <$> (simulateQ worldOracle p).run (cacheOfTable (mkSecretQ sk) fSec secretOrd ∅))]
  exact preplant_table_eq p (mkSecretQ sk)
    (fun s₁ s₂ _ _ hne heq => hne (w3QSecret_inj.mp heq).2)
    secretOrd secretOrd_nodup mem_secretOrd ∅
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => rfl)

/-! ### 3. Tape-Backed Real World Oracle & Exact Pre-Sampling Equivalence -/

/-- Conditional CPORS index distribution matching `w3Config.idxAccept`. -/
noncomputable abbrev w3IdxDist : ProbComp CporsIdx :=
  condIdxDist w3IdxAccept w3IdxAccept_nonempty

/-- Real-world oracle on `W3Marked` that consumes pre-sampled `(pos, idx, h)` rows from `tapeRem`
on uncached accepting `.honestSignPow` queries and delegates everything else to `worldOracle`. -/
def tapeWorldStep (sk : SecretKey) :
    QueryImpl W3Marked (StateT (QueryCache HashSpec × DigestTape) ProbComp)
  | .honestSignPow m r ctr => fun (c, rem) =>
      let q := w3QHmsg ctr m r
      match c q with
      | some y => pure (y, (c, rem))
      | none => do
          let powBits ← ($ᵗ BitVec 16 : ProbComp (BitVec 16))
          let idxRaw ← ($ᵗ CporsIdx : ProbComp CporsIdx)
          let restBits ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
          if powOk powBits && w3IdxAccept idxRaw then
            match rem with
            | row :: rem' =>
                let y := w3SplitHmsg.symm (row.1, powBits, row.2.1, row.2.2, restBits)
                pure (y, (c.cacheQuery q y, rem'))
            | [] => do
                let pos ← ($ᵗ Pos : ProbComp Pos)
                let h ← ($ᵗ CporsH : ProbComp CporsH)
                let y := w3SplitHmsg.symm (pos, powBits, idxRaw, h, restBits)
                pure (y, (c.cacheQuery q y, []))
          else do
            let pos ← ($ᵗ Pos : ProbComp Pos)
            let h ← ($ᵗ CporsH : ProbComp CporsH)
            let y := w3SplitHmsg.symm (pos, powBits, idxRaw, h, restBits)
            pure (y, (c.cacheQuery q y, rem))
  | .coin n => fun (c, rem) => do
      let (a, c') ← (simulateQ worldOracle (w3Expand sk (.coin n))).run c
      pure (a, (c', rem))
  | .honestKeygen => fun (c, rem) => do
      let (a, c') ← (simulateQ worldOracle (w3Expand sk .honestKeygen)).run c
      pure (a, (c', rem))
  | .honestSignR m => fun (c, rem) => do
      let (a, c') ← (simulateQ worldOracle (w3Expand sk (.honestSignR m))).run c
      pure (a, (c', rem))
  | .honestSignBody pos idxs hs r powCtr => fun (c, rem) => do
      let (a, c') ← (simulateQ worldOracle (w3Expand sk (.honestSignBody pos idxs hs r powCtr))).run c
      pure (a, (c', rem))
  | .pub raw => fun (c, rem) => do
      let (a, c') ← (simulateQ worldOracle (w3Expand sk (.pub raw))).run c
      pure (a, (c', rem))

private theorem run_worldOracle_query (q : Query) (c : QueryCache HashSpec) :
    (simulateQ worldOracle (liftM (HashSpec.query q) : OracleComp World (BitVec 256))).run c =
      (HashSpec.randomOracle q).run c := by
  change (simulateQ worldOracle (liftM (OracleSpec.query (spec := World) (.inr q)))).run c = _
  rw [simulateQ_query]
  change (id <$> worldOracle (.inr q)).run c = _
  rw [id_map]; rfl

private theorem evalSPMF_worldOracle_hmsg_none (q : Query) (c : QueryCache HashSpec)
    (hc : c q = none) :
    ((simulateQ worldOracle (liftM (HashSpec.query q) : OracleComp World (BitVec 256))).run c) =
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, c.cacheQuery q y) := by
  rw [run_worldOracle_query, randomOracle.run_eq, hc]

theorem evalSPMF_tapeWorld_eq_world {α : Type} (sk : SecretKey) (p : OracleComp W3Marked α) :
    ∀ (N : Nat) (c : QueryCache HashSpec),
      𝒮[sampleDigestTape w3IdxDist N >>= fun tape =>
          Prod.fst <$> (simulateQ (tapeWorldStep sk) p).run (c, tape)] =
      𝒮[Prod.fst <$> (simulateQ worldOracle (simulateQ (w3Expand sk) p)).run c] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      intro N c
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      exact evalSPMF_bind_ignore (sampleDigestTape w3IdxDist N) (pure a)
  | query_bind q k ih =>
      intro N c
      have hL : ∀ tape,
          Prod.fst <$> (simulateQ (tapeWorldStep sk) (liftM (OracleSpec.query q) >>= k)).run (c, tape) =
            (tapeWorldStep sk q).run (c, tape) >>= fun res =>
              Prod.fst <$> (simulateQ (tapeWorldStep sk) (k res.1)).run res.2 := by
        intro tape
        rw [simulateQ_query_bind, StateT.run_bind, map_bind]; rfl
      have hR :
          Prod.fst <$> (simulateQ worldOracle (simulateQ (w3Expand sk) (liftM (OracleSpec.query q) >>= k))).run c =
            (simulateQ worldOracle (w3Expand sk q)).run c >>= fun res =>
              Prod.fst <$> (simulateQ worldOracle (simulateQ (w3Expand sk) (k res.1))).run res.2 := by
        have hq : simulateQ (w3Expand sk) (liftM (OracleSpec.query q) >>= k) =
            w3Expand sk q >>= fun y => simulateQ (w3Expand sk) (k y) := by
          rw [simulateQ_query_bind]; rfl
        rw [hq, simulateQ_bind, StateT.run_bind, map_bind]
      simp_rw [hL, hR]
      cases q with
      | coin n =>
          have hstep : ∀ tape,
              (tapeWorldStep sk (.coin n)).run (c, tape) =
                (simulateQ worldOracle (w3Expand sk (.coin n))).run c >>= fun res => pure (res.1, (res.2, tape)) :=
            fun _ => rfl
          simp_rw [hstep, bind_assoc, pure_bind]
          rw [evalSPMF_bind_bind_swap]
          exact evalSPMF_bind_congr _ _ _ fun res => ih res.1 N res.2
      | honestKeygen =>
          have hstep : ∀ tape,
              (tapeWorldStep sk .honestKeygen).run (c, tape) =
                (simulateQ worldOracle (w3Expand sk .honestKeygen)).run c >>= fun res => pure (res.1, (res.2, tape)) :=
            fun _ => rfl
          simp_rw [hstep, bind_assoc, pure_bind]
          rw [evalSPMF_bind_bind_swap]
          exact evalSPMF_bind_congr _ _ _ fun res => ih res.1 N res.2
      | honestSignR m =>
          have hstep : ∀ tape,
              (tapeWorldStep sk (.honestSignR m)).run (c, tape) =
                (simulateQ worldOracle (w3Expand sk (.honestSignR m))).run c >>= fun res => pure (res.1, (res.2, tape)) :=
            fun _ => rfl
          simp_rw [hstep, bind_assoc, pure_bind]
          rw [evalSPMF_bind_bind_swap]
          exact evalSPMF_bind_congr _ _ _ fun res => ih res.1 N res.2
      | honestSignBody pos idxs hs r powCtr =>
          have hstep : ∀ tape,
              (tapeWorldStep sk (.honestSignBody pos idxs hs r powCtr)).run (c, tape) =
                (simulateQ worldOracle (w3Expand sk (.honestSignBody pos idxs hs r powCtr))).run c >>=
                  fun res => pure (res.1, (res.2, tape)) :=
            fun _ => rfl
          simp_rw [hstep, bind_assoc, pure_bind]
          rw [evalSPMF_bind_bind_swap]
          exact evalSPMF_bind_congr _ _ _ fun res => ih res.1 N res.2
      | pub raw =>
          have hstep : ∀ tape,
              (tapeWorldStep sk (.pub raw)).run (c, tape) =
                (simulateQ worldOracle (w3Expand sk (.pub raw))).run c >>= fun res => pure (res.1, (res.2, tape)) :=
            fun _ => rfl
          simp_rw [hstep, bind_assoc, pure_bind]
          rw [evalSPMF_bind_bind_swap]
          exact evalSPMF_bind_congr _ _ _ fun res => ih res.1 N res.2
      | honestSignPow m r ctr =>
          let qh := w3QHmsg ctr m r
          rcases hc : c qh with _ | y
          · have hw : (simulateQ worldOracle (w3Expand sk (.honestSignPow m r ctr))).run c =
                ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, c.cacheQuery qh y) :=
              evalSPMF_worldOracle_hmsg_none qh c hc
            rw [hw]
            simp only [bind_assoc, pure_bind]
            let cont : BitVec 256 → ProbComp α := fun y =>
              Prod.fst <$> (simulateQ worldOracle (simulateQ (w3Expand sk) (k y))).run (c.cacheQuery qh y)
            have hlhs_step : ∀ tape,
                (tapeWorldStep sk (.honestSignPow m r ctr)).run (c, tape) >>= (fun res =>
                  Prod.fst <$> (simulateQ (tapeWorldStep sk) (k res.1)).run res.2) =
                (do
                  let powBits ← ($ᵗ BitVec 16 : ProbComp (BitVec 16))
                  let idxRaw ← ($ᵗ CporsIdx : ProbComp CporsIdx)
                  let restBits ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
                  if powOk powBits && w3IdxAccept idxRaw then
                    match tape with
                    | row :: rem' =>
                        let y := w3SplitHmsg.symm (row.1, powBits, row.2.1, row.2.2, restBits)
                        Prod.fst <$> (simulateQ (tapeWorldStep sk) (k y)).run (c.cacheQuery qh y, rem')
                    | [] => do
                        let pos ← ($ᵗ Pos : ProbComp Pos)
                        let h ← ($ᵗ CporsH : ProbComp CporsH)
                        let y := w3SplitHmsg.symm (pos, powBits, idxRaw, h, restBits)
                        Prod.fst <$> (simulateQ (tapeWorldStep sk) (k y)).run (c.cacheQuery qh y, [])
                  else do
                    let pos ← ($ᵗ Pos : ProbComp Pos)
                    let h ← ($ᵗ CporsH : ProbComp CporsH)
                    let y := w3SplitHmsg.symm (pos, powBits, idxRaw, h, restBits)
                    Prod.fst <$> (simulateQ (tapeWorldStep sk) (k y)).run (c.cacheQuery qh y, tape)) := by
              intro tape
              dsimp only [tapeWorldStep, StateT.run]
              change (match c qh with | some y => _ | none => _) >>= _ = _
              rw [hc]
              simp only [bind_assoc]
              refine bind_congr fun powBits => bind_congr fun idxRaw => bind_congr fun restBits => ?_
              split_ifs
              · cases tape with
                | nil => simp only [bind_assoc, pure_bind]; rfl
                | cons row rem' => simp only [pure_bind]; rfl
              · simp only [bind_assoc, pure_bind]; rfl
            simp_rw [hlhs_step]
            rw [evalSPMF_bind_bind_swap]
            cases N with
            | zero =>
                have hrhs_split :
                    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= cont] =
                    𝒮[do
                        let powBits ← ($ᵗ BitVec 16 : ProbComp (BitVec 16))
                        let idxRaw ← ($ᵗ CporsIdx : ProbComp CporsIdx)
                        let restBits ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
                        let pos ← ($ᵗ Pos : ProbComp Pos)
                        let h ← ($ᵗ CporsH : ProbComp CporsH)
                        cont (w3SplitHmsg.symm (pos, powBits, idxRaw, h, restBits))] := by
                  rw [evalSPMF_bind, ← splitHmsg_sample_eq w3SplitHmsg, ← evalSPMF_bind]
                  simp only [bind_assoc, pure_bind]
                rw [hrhs_split]
                refine evalSPMF_bind_congr _ _ _ fun powBits => ?_
                rw [evalSPMF_bind_bind_swap]
                refine evalSPMF_bind_congr _ _ _ fun idxRaw => ?_
                rw [evalSPMF_bind_bind_swap]
                refine evalSPMF_bind_congr _ _ _ fun restBits => ?_
                simp only [sampleDigestTape, pure_bind, ite_self]
                refine evalSPMF_bind_congr _ _ _ fun pos =>
                  evalSPMF_bind_congr _ _ _ fun h => ?_
                let y := w3SplitHmsg.symm (pos, powBits, idxRaw, h, restBits)
                have ih0 := ih y 0 (c.cacheQuery qh y)
                simpa [sampleDigestTape, cont] using ih0
            | succ n =>
                have hrhs_cond :
                    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= cont] =
                    𝒮[do
                        let powBits ← ($ᵗ BitVec 16 : ProbComp (BitVec 16))
                        let idxRaw ← ($ᵗ CporsIdx : ProbComp CporsIdx)
                        let restBits ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
                        if powOk powBits && w3IdxAccept idxRaw then do
                          let row ← sampleDigestRow w3IdxDist
                          cont (w3SplitHmsg.symm (row.1, powBits, row.2.1, row.2.2, restBits))
                        else do
                          let pos ← ($ᵗ Pos : ProbComp Pos)
                          let h ← ($ᵗ CporsH : ProbComp CporsH)
                          cont (w3SplitHmsg.symm (pos, powBits, idxRaw, h, restBits))] := by
                  rw [evalSPMF_bind, ← condHmsg_sample_eq w3SplitHmsg w3IdxAccept w3IdxAccept_nonempty,
                    ← evalSPMF_bind]
                  simp only [bind_assoc]
                  refine evalSPMF_bind_congr _ _ _ fun powBits =>
                    evalSPMF_bind_congr _ _ _ fun idxRaw =>
                    evalSPMF_bind_congr _ _ _ fun restBits => ?_
                  split_ifs <;> simp only [bind_assoc, pure_bind]
                rw [hrhs_cond]
                refine evalSPMF_bind_congr _ _ _ fun powBits => ?_
                rw [evalSPMF_bind_bind_swap]
                refine evalSPMF_bind_congr _ _ _ fun idxRaw => ?_
                rw [evalSPMF_bind_bind_swap]
                refine evalSPMF_bind_congr _ _ _ fun restBits => ?_
                by_cases hacc : (powOk powBits && w3IdxAccept idxRaw) = true
                · simp_rw [if_pos hacc]
                  simp only [sampleDigestTape, bind_assoc, pure_bind]
                  refine evalSPMF_bind_congr _ _ _ fun row => ?_
                  exact ih (w3SplitHmsg.symm (row.1, powBits, row.2.1, row.2.2, restBits)) n (c.cacheQuery qh _)
                · simp_rw [if_neg hacc]
                  rw [evalSPMF_bind_bind_swap]
                  refine evalSPMF_bind_congr _ _ _ fun pos => ?_
                  rw [evalSPMF_bind_bind_swap]
                  refine evalSPMF_bind_congr _ _ _ fun h => ?_
                  exact ih (w3SplitHmsg.symm (pos, powBits, idxRaw, h, restBits)) (n + 1) (c.cacheQuery qh _)
          · have hw : (simulateQ worldOracle (w3Expand sk (.honestSignPow m r ctr))).run c =
                pure (y, c) := by
              dsimp only [w3Expand]
              rw [run_worldOracle_query, randomOracle.run_eq, hc]
            have ht : ∀ tape,
                (tapeWorldStep sk (.honestSignPow m r ctr)).run (c, tape) = pure (y, (c, tape)) := by
              intro tape
              dsimp only [tapeWorldStep, StateT.run]
              change (match c qh with | some y => _ | none => _) = _
              rw [hc]
            simp_rw [hw, ht, pure_bind]
            exact ih y N c

theorem evalSPMF_planted_tapeWorld_eq_world {α : Type} (sk : SecretKey)
    (p : OracleComp W3Marked α) :
    𝒮[do
        let tape ← sampleDigestTape w3IdxDist N_LIFE
        let rest ← w3RestLaw
        let g ← ($ᵗ Table W3Source : ProbComp (Table W3Source))
        Prod.fst <$> (simulateQ (tapeWorldStep sk) p).run
          (plantedCache sk g rest.1 rest.2, tape)] =
    𝒮[Prod.fst <$> (simulateQ worldOracle (simulateQ (w3Expand sk) p)).run ∅] := by
  calc
    𝒮[do
        let tape ← sampleDigestTape w3IdxDist N_LIFE
        let rest ← w3RestLaw
        let g ← ($ᵗ Table W3Source : ProbComp (Table W3Source))
        Prod.fst <$> (simulateQ (tapeWorldStep sk) p).run
          (plantedCache sk g rest.1 rest.2, tape)]
        = 𝒮[do
            let rest ← w3RestLaw
            let g ← ($ᵗ Table W3Source : ProbComp (Table W3Source))
            let tape ← sampleDigestTape w3IdxDist N_LIFE
            Prod.fst <$> (simulateQ (tapeWorldStep sk) p).run
              (plantedCache sk g rest.1 rest.2, tape)] := by
          rw [evalSPMF_bind_bind_swap]
          refine evalSPMF_bind_congr _ _ _ fun rest => ?_
          rw [evalSPMF_bind_bind_swap]
    _ = 𝒮[do
            let rest ← w3RestLaw
            let g ← ($ᵗ Table W3Source : ProbComp (Table W3Source))
            Prod.fst <$> (simulateQ worldOracle (simulateQ (w3Expand sk) p)).run
              (plantedCache sk g rest.1 rest.2)] := by
          refine evalSPMF_bind_congr _ _ _ fun rest => evalSPMF_bind_congr _ _ _ fun g =>
            evalSPMF_tapeWorld_eq_world sk p N_LIFE (plantedCache sk g rest.1 rest.2)
    _ = 𝒮[Prod.fst <$> (simulateQ worldOracle (simulateQ (w3Expand sk) p)).run ∅] :=
          evalSPMF_planted_eq_empty sk (simulateQ (w3Expand sk) p)

/-! ### 4. Deterministic Evaluation of `keygenCore` & `signBodyCore` on Planted Caches -/

/-- Cache `c` agrees with `plantedCache sk g hi wp` on all planted secret, circuit, and WOTS+C
grinding-prefix queries. -/
structure ExtendsPlanted (sk : SecretKey) (g : Table W3Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (c : QueryCache HashSpec) : Prop where
  secret : ∀ sp : W3SecretPair,
    c (w3QSecret sk sp) = some (BlindConfig.combine128 (g (.inl (sp, false))) (g (.inl (sp, true))))
  site : ∀ v : W3PublicSite,
    c (w3QSite v ((w3Parents v).map g)) = some (BlindConfig.combine128 (g (.inr v)) (hi v))
  digestC : ∀ (wid : W3WotsId) (k : Nat) (y : BitVec 256),
    (wp wid)[k]? = some y →
    c (w3QDigestC wid (g (w3ChildRoot wid)) (BitVec.ofNat 24 k)) = some y

theorem extendsPlanted_plantedCache (sk : SecretKey) (g : Table W3Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hlen : ∀ w, (wp w).length ≤ T_WOTS) :
    ExtendsPlanted sk g hi wp (plantedCache sk g hi wp) where
  secret sp := plantedCache_secret sk g hi wp sp
  site v := plantedCache_site sk g hi wp v
  digestC wid _ _ hk := plantedCache_digestC sk g hi wp wid (hlen wid) hk

theorem ExtendsPlanted.cacheQuery {sk g hi wp c} (h : ExtendsPlanted sk g hi wp c)
    {q : Query} (hnone : c q = none) (y : BitVec 256) :
    ExtendsPlanted sk g hi wp (c.cacheQuery q y) where
  secret sp := by
    have hne : w3QSecret sk sp ≠ q := fun heq => by rw [← heq, h.secret sp] at hnone; simp at hnone
    rw [QueryCache.cacheQuery_of_ne c y hne]; exact h.secret sp
  site v := by
    have hne : w3QSite v ((w3Parents v).map g) ≠ q := fun heq => by rw [← heq, h.site v] at hnone; simp at hnone
    rw [QueryCache.cacheQuery_of_ne c y hne]; exact h.site v
  digestC wid k z hk := by
    have hne : w3QDigestC wid (g (w3ChildRoot wid)) (BitVec.ofNat 24 k) ≠ q := fun heq => by
      rw [← heq, h.digestC wid k z hk] at hnone; simp at hnone
    rw [QueryCache.cacheQuery_of_ne c y hne]; exact h.digestC wid k z hk

private theorem run_world_hashQuery {q : Query} {y : BitVec 256} {c : QueryCache HashSpec}
    (hc : c q = some y) :
    (simulateQ worldOracle (liftM (HashSpec.query q) : OracleComp World (BitVec 256))).run c =
      pure (y, c) := by
  rw [run_worldOracle_query, randomOracle.run_eq, hc]

private theorem run_world_bind {α β : Type} {p : OracleComp HashSpec α}
    {k : α → OracleComp HashSpec β} {c : QueryCache HashSpec} {a : α} {b : β}
    (hp : (simulateQ worldOracle (liftM p : OracleComp World α)).run c = pure (a, c))
    (hk : (simulateQ worldOracle (liftM (k a) : OracleComp World β)).run c = pure (b, c)) :
    (simulateQ worldOracle (liftM (p >>= k) : OracleComp World β)).run c = pure (b, c) := by
  rw [liftM_bind, simulateQ_bind, StateT.run_bind, hp, pure_bind, hk]

private theorem run_world_map {α β : Type} (f : α → β) {p : OracleComp HashSpec α}
    {c : QueryCache HashSpec} {a : α} {b : β}
    (hp : (simulateQ worldOracle (liftM p : OracleComp World α)).run c = pure (a, c))
    (hfa : f a = b) :
    (simulateQ worldOracle (liftM (f <$> p) : OracleComp World β)).run c = pure (b, c) := by
  subst hfa
  rw [map_eq_bind_pure_comp]
  exact run_world_bind hp (by simp)

/-! #### 4a. Planted Evaluation of CPORS+FP (`cpLeaf`, `cpTree`, `octHarvestAux`, `cpSign`) -/

private theorem eval_cpLeaf_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (pos : BitVec 43) (gIdx : Nat) (hg : gIdx < 131072) :
    ∃ cTab : Nat → Bytes 16,
      (simulateQ worldOracle (liftM (cpLeaf pos gIdx (g (cpChainSource pos gIdx 0))) :
        OracleComp World _)).run c =
        pure ((g (cpNodeSource pos 0 gIdx), cTab), c) ∧
      (∀ h < 2, cTab h = g (cpChainSource pos gIdx h)) := by
  have h0 : (simulateQ worldOracle (liftM (hashCpChain pos gIdx 0 (g (cpChainSource pos gIdx 0))) :
      OracleComp World _)).run c =
      pure (g (cpChainSource pos gIdx 1), c) := by
    unfold hashCpChain
    have hq := hpl.site (.cpChain pos ⟨gIdx, hg⟩ ⟨0, by decide⟩)
    have hpar : w3QSite (.cpChain pos ⟨gIdx, hg⟩ ⟨0, by decide⟩)
        ((w3Parents (.cpChain pos ⟨gIdx, hg⟩ ⟨0, by decide⟩)).map g) =
        qCpChain (pos48 pos) (addr16 gIdx) (addr16 (gIdx / 2 ^ 16)) (addr16 0)
          (g (cpChainSource pos gIdx 0)) := by
      simp [w3QSite, w3Parents, cpChainSource, Nat.mod_eq_of_lt hg]
    rw [hpar] at hq
    have hres : g (.inr (.cpChain pos ⟨gIdx, hg⟩ ⟨0, by decide⟩)) = g (cpChainSource pos gIdx 1) := by
      simp [cpChainSource, Nat.mod_eq_of_lt hg]
    exact run_world_map trunc128 (run_world_hashQuery hq) (by rw [trunc128_combine128, hres])
  have h1 : (simulateQ worldOracle (liftM (hashCpChain pos gIdx 1 (g (cpChainSource pos gIdx 1))) :
      OracleComp World _)).run c =
      pure (g (cpNodeSource pos 0 gIdx), c) := by
    unfold hashCpChain
    have hq := hpl.site (.cpChain pos ⟨gIdx, hg⟩ ⟨1, by decide⟩)
    have hpar : w3QSite (.cpChain pos ⟨gIdx, hg⟩ ⟨1, by decide⟩)
        ((w3Parents (.cpChain pos ⟨gIdx, hg⟩ ⟨1, by decide⟩)).map g) =
        qCpChain (pos48 pos) (addr16 gIdx) (addr16 (gIdx / 2 ^ 16)) (addr16 1)
          (g (cpChainSource pos gIdx 1)) := by
      simp [w3QSite, w3Parents, cpChainSource, Nat.mod_eq_of_lt hg]
    rw [hpar] at hq
    have hres : g (.inr (.cpChain pos ⟨gIdx, hg⟩ ⟨1, by decide⟩)) = g (cpNodeSource pos 0 gIdx) := by
      simp [cpNodeSource, Nat.mod_eq_of_lt hg]
    exact run_world_map trunc128 (run_world_hashQuery hq) (by rw [trunc128_combine128, hres])
  refine ⟨fun h => if h = 0 then g (cpChainSource pos gIdx 0) else g (cpChainSource pos gIdx 1), ?_, ?_⟩
  · unfold cpLeaf
    exact run_world_bind h0 (run_world_bind h1 (by simp))
  · intro h hh
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> simp

private theorem cpNodeSource_eq_cpNode (pos : BitVec 43) (t : Nat) (ht : t ≤ 16)
    (idx : Nat) (hidx : idx < 2 ^ (16 - t)) :
    cpNodeSource pos (t + 1) idx = .inr (.cpNode pos ⟨t, by omega⟩ ⟨idx, hidx⟩) := by
  unfold cpNodeSource
  have hne : t + 1 ≠ 0 := Nat.succ_ne_zero t
  have hm1 : t % 17 = t := Nat.mod_eq_of_lt (by omega)
  simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
  congr 1
  have hfn : ∀ (a b : Fin 17) (hab : a = b) (x : Fin (2 ^ (16 - a.val))) (y : Fin (2 ^ (16 - b.val))),
      x.val = y.val → W3PublicSite.cpNode pos a x = W3PublicSite.cpNode pos b y := by
    rintro a _ rfl x y hxy; exact congrArg _ (Fin.ext hxy)
  apply hfn _ _ (Fin.ext hm1)
  dsimp only
  simp only [hm1]
  exact Nat.mod_eq_of_lt hidx

private theorem eval_cpTree_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (pos : BitVec 43) :
    ∀ (t : Nat) (_ht : t ≤ 16) (sp : Nat) (_hdvd : 2 ^ t ∣ sp) (_hbd : sp + 2 ^ t ≤ 2 ^ 16),
      ∃ tab : CpTab,
        (simulateQ worldOracle (liftM (cpTree pos sk t sp) : OracleComp World _)).run c =
          pure ((g (cpNodeSource pos (t + 1) (sp / 2 ^ t)), tab), c) ∧
        (∀ gIdx h, 2 * sp ≤ gIdx → gIdx < 2 * (sp + 2 ^ t) → h < 2 →
          tab.chain gIdx h = g (cpChainSource pos gIdx h)) ∧
        (∀ l n, l ≤ t + 1 → 2 * sp ≤ n * 2 ^ l → n * 2 ^ l < 2 * (sp + 2 ^ t) →
          tab.node l n = g (cpNodeSource pos l n))
  | 0, _, sp, _, hbd => by
      have hsp_lt : sp < 2 ^ 16 := by simpa using hbd
      have hg0_lt : 2 * sp < 131072 := by omega
      have hg1_lt : 2 * sp + 1 < 131072 := by omega
      have hprf : (simulateQ worldOracle (liftM (hashPrf2Cp pos sp sk) : OracleComp World _)).run c =
          pure ((g (cpChainSource pos (2 * sp) 0), g (cpChainSource pos (2 * sp + 1) 0)), c) := by
        unfold hashPrf2Cp
        have hq := hpl.secret (.cpors pos ⟨sp, hsp_lt⟩)
        have hres : (g (.inl (.cpors pos ⟨sp, hsp_lt⟩, false)), g (.inl (.cpors pos ⟨sp, hsp_lt⟩, true))) =
            (g (cpChainSource pos (2 * sp) 0), g (cpChainSource pos (2 * sp + 1) 0)) := by
          have hd0 : (2 * sp) / 2 = sp := by omega
          have hm0 : (2 * sp) % 2 = 0 := by omega
          have hd1 : (2 * sp + 1) / 2 = sp := by omega
          have hm1 : (2 * sp + 1) % 2 = 1 := by omega
          simp [cpChainSource, Nat.mod_eq_of_lt hg0_lt, Nat.mod_eq_of_lt hg1_lt, hd0, hm0, hd1, hm1]
        exact run_world_map splitPrf2 (run_world_hashQuery hq) (by rw [splitPrf2_combine128, hres])
      obtain ⟨c0, hl0, hc0⟩ := eval_cpLeaf_planted hpl pos (2 * sp) hg0_lt
      obtain ⟨c1, hl1, hc1⟩ := eval_cpLeaf_planted hpl pos (2 * sp + 1) hg1_lt
      have hnode : (simulateQ worldOracle (liftM (hashCpNode pos 1 sp
          (g (cpNodeSource pos 0 (2 * sp))) (g (cpNodeSource pos 0 (2 * sp + 1)))) :
          OracleComp World _)).run c = pure (g (cpNodeSource pos 1 sp), c) := by
        unfold hashCpNode
        have hq := hpl.site (.cpNode pos ⟨0, by decide⟩ ⟨sp, by simpa using hsp_lt⟩)
        have hpar : w3QSite (.cpNode pos ⟨0, by decide⟩ ⟨sp, by simpa using hsp_lt⟩)
            ((w3Parents (.cpNode pos ⟨0, by decide⟩ ⟨sp, by simpa using hsp_lt⟩)).map g) =
            qCpNode (pos48 pos) (addr16 1) (addr16 sp)
              (g (cpNodeSource pos 0 (2 * sp))) (g (cpNodeSource pos 0 (2 * sp + 1))) := by
          simp [w3QSite, w3Parents, cpNodeSource, Nat.mod_eq_of_lt hg0_lt, Nat.mod_eq_of_lt hg1_lt]
        rw [hpar] at hq
        have hres : g (.inr (.cpNode pos ⟨0, by decide⟩ ⟨sp, by simpa using hsp_lt⟩)) =
            g (cpNodeSource pos 1 sp) := by
          rw [cpNodeSource_eq_cpNode pos 0 (by decide) sp (by simpa using hsp_lt)]
        exact run_world_map trunc128 (run_world_hashQuery hq) (by rw [trunc128_combine128, hres])
      refine ⟨{ chain := fun gIdx h => if gIdx = 2 * sp then c0 h else c1 h
                node := fun l n => if l = 0 then (if n = 2 * sp then g (cpNodeSource pos 0 (2 * sp))
                    else g (cpNodeSource pos 0 (2 * sp + 1))) else g (cpNodeSource pos 1 sp) }, ?_, ?_, ?_⟩
      · unfold cpTree
        refine run_world_bind hprf (run_world_bind hl0 (run_world_bind hl1 (run_world_bind hnode ?_)))
        simp [Nat.div_one]
      · intro gIdx h hge hlt hh
        have : gIdx = 2 * sp ∨ gIdx = 2 * sp + 1 := by omega
        rcases this with rfl | rfl
        · simp [hc0 h hh]
        · simp [hc1 h hh]
      · intro l n hl hge hlt
        rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
        · have : n = 2 * sp ∨ n = 2 * sp + 1 := by simp at hge hlt; omega
          rcases this with rfl | rfl
          · simp
          · simp
        · have : n = sp := by simp at hge hlt; omega
          subst this; simp
  | t + 1, ht, sp, hdvd, hbd => by
      have hdvdL : 2 ^ t ∣ sp := dvd_trans (pow_dvd_pow 2 (Nat.le_succ t)) hdvd
      have hdvdR : 2 ^ t ∣ sp + 2 ^ t := dvd_add hdvdL (dvd_refl _)
      have hpow2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ, Nat.mul_two]
      obtain ⟨lt, hL, hLc, hLn⟩ := eval_cpTree_planted hpl pos t (by omega) sp hdvdL (by omega)
      obtain ⟨rt, hR, hRc, hRn⟩ := eval_cpTree_planted hpl pos t (by omega) (sp + 2 ^ t) hdvdR (by omega)
      have hidx_lt : sp / 2 ^ (t + 1) < 2 ^ (16 - (t + 1)) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (t + 1))]
        have hpow : 2 ^ (16 - (t + 1)) * 2 ^ (t + 1) = 2 ^ 16 := by rw [← pow_add]; congr 1; omega
        have hpos := Nat.two_pow_pos (t + 1)
        rw [hpow]; omega
      have hdivL : sp / 2 ^ t = 2 * (sp / 2 ^ (t + 1)) := by
        obtain ⟨q, rfl⟩ := hdvd
        rw [show 2 ^ (t + 1) * q = 2 ^ t * (2 * q) by rw [pow_succ]; ring]
        rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos t)]
        rw [show 2 ^ t * (2 * q) = 2 ^ (t + 1) * q by rw [pow_succ]; ring]
        rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos (t + 1))]
      have hdivR : (sp + 2 ^ t) / 2 ^ t = 2 * (sp / 2 ^ (t + 1)) + 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos t), hdivL]
      have hnode : (simulateQ worldOracle (liftM (hashCpNode pos (t + 2) (sp / 2 ^ (t + 1))
          (g (cpNodeSource pos (t + 1) (sp / 2 ^ t)))
          (g (cpNodeSource pos (t + 1) ((sp + 2 ^ t) / 2 ^ t)))) :
          OracleComp World _)).run c =
          pure (g (cpNodeSource pos (t + 2) (sp / 2 ^ (t + 1))), c) := by
        unfold hashCpNode
        have hq := hpl.site (.cpNode pos ⟨t + 1, by omega⟩ ⟨sp / 2 ^ (t + 1), hidx_lt⟩)
        have hidxL : 2 * (sp / 2 ^ (t + 1)) < 2 ^ (16 - t) := by
          have : 2 ^ (16 - t) = 2 * 2 ^ (16 - (t + 1)) := by
            rw [show 16 - t = (16 - (t + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
          omega
        have hidxR : 2 * (sp / 2 ^ (t + 1)) + 1 < 2 ^ (16 - t) := by
          have : 2 ^ (16 - t) = 2 * 2 ^ (16 - (t + 1)) := by
            rw [show 16 - t = (16 - (t + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
          omega
        have hpar : w3QSite (.cpNode pos ⟨t + 1, by omega⟩ ⟨sp / 2 ^ (t + 1), hidx_lt⟩)
            ((w3Parents (.cpNode pos ⟨t + 1, by omega⟩ ⟨sp / 2 ^ (t + 1), hidx_lt⟩)).map g) =
            qCpNode (pos48 pos) (addr16 (t + 2)) (addr16 (sp / 2 ^ (t + 1)))
              (g (cpNodeSource pos (t + 1) (sp / 2 ^ t)))
              (g (cpNodeSource pos (t + 1) ((sp + 2 ^ t) / 2 ^ t))) := by
          dsimp only [w3QSite, w3Parents]
          simp only [Nat.succ_ne_zero, ↓reduceDIte, List.map_cons, List.map_nil,
            List.getD_cons_zero, List.getD_cons_succ]
          rw [hdivL, hdivR,
            cpNodeSource_eq_cpNode pos t (by omega) (2 * (sp / 2 ^ (t + 1))) hidxL,
            cpNodeSource_eq_cpNode pos t (by omega) (2 * (sp / 2 ^ (t + 1)) + 1) hidxR]
          rfl
        rw [hpar] at hq
        have hres : g (.inr (.cpNode pos ⟨t + 1, by omega⟩ ⟨sp / 2 ^ (t + 1), hidx_lt⟩)) =
            g (cpNodeSource pos (t + 2) (sp / 2 ^ (t + 1))) := by
          rw [cpNodeSource_eq_cpNode pos (t + 1) ht (sp / 2 ^ (t + 1)) hidx_lt]
        exact run_world_map trunc128 (run_world_hashQuery hq) (by rw [trunc128_combine128, hres])
      refine ⟨{ chain := fun gIdx h => if gIdx < 2 * (sp + 2 ^ t) then lt.chain gIdx h else rt.chain gIdx h
                node := fun l n =>
                  if l = t + 2 then g (cpNodeSource pos (t + 2) (sp / 2 ^ (t + 1)))
                  else if n * 2 ^ l < 2 * (sp + 2 ^ t) then lt.node l n else rt.node l n }, ?_, ?_, ?_⟩
      · unfold cpTree
        exact run_world_bind hL (run_world_bind hR (run_world_bind hnode (by simp)))
      · intro gIdx h hge hlt hh
        dsimp only
        split_ifs with hmid
        · exact hLc gIdx h hge hmid hh
        · exact hRc gIdx h (by omega) (by omega) hh
      · intro l n hl hge hlt
        dsimp only
        split_ifs with htop hmid
        · subst htop
          obtain ⟨q, rfl⟩ := hdvd
          have hdiv_eq : (2 ^ (t + 1) * q) / 2 ^ (t + 1) = q :=
            Nat.mul_div_cancel_left q (Nat.two_pow_pos (t + 1))
          have h2eq : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [pow_succ, Nat.mul_comm]
          have hn : n = q := by
            rw [h2eq] at hge hlt
            have h1 : 2 ^ (t + 1) * (2 * q) ≤ 2 ^ (t + 1) * (2 * n) := by linarith
            have h2 : 2 ^ (t + 1) * (2 * n) < 2 ^ (t + 1) * (2 * q + 2) := by linarith
            have hpos := Nat.two_pow_pos (t + 1)
            have h1' : 2 * q ≤ 2 * n := Nat.le_of_mul_le_mul_left h1 hpos
            have h2' : 2 * n < 2 * q + 2 := Nat.lt_of_mul_lt_mul_left h2
            omega
          rw [hdiv_eq, hn]
        · exact hLn l n (by omega) hge hmid
        · exact hRn l n (by omega) (by omega) (by omega)

private theorem sibIdx_lt_two_pow {k x : Nat} (hk : 1 ≤ k) (hx : x < 2 ^ k) :
    sibIdx x < 2 ^ k := by
  have heven : 2 ∣ 2 ^ k := by
    rw [show k = (k - 1) + 1 by omega, pow_succ]; exact Nat.dvd_mul_left 2 _
  obtain ⟨m, hm⟩ := heven
  unfold sibIdx
  split_ifs with hmod <;> omega

private theorem octHarvestStep_eq_sources (pos : BitVec 43) (tab : CpTab) (g : Table W3Source)
    (l : Nat) (hl : l < 17)
    (htab : ∀ n < 2 ^ (17 - l), tab.node l n = g (cpNodeSource pos l n)) :
    ∀ nodes : List Nat, (∀ x ∈ nodes, x < 2 ^ (17 - l)) →
      (octHarvestStep tab l nodes).1 = (octAuthSourcesStep pos l nodes).1 ∧
      (octHarvestStep tab l nodes).2 = (octAuthSourcesStep pos l nodes).2.map g ∧
      (∀ p ∈ (octHarvestStep tab l nodes).1, p < 2 ^ (17 - (l + 1)))
  | [], _ => by simp [octHarvestStep, octAuthSourcesStep]
  | [x], hlt => by
      have hx : x < 2 ^ (17 - l) := hlt x (List.mem_singleton_self _)
      have hsib : sibIdx x < 2 ^ (17 - l) := sibIdx_lt_two_pow (by omega) hx
      have hdiv : x / 2 < 2 ^ (17 - (l + 1)) := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        have : 2 ^ (17 - (l + 1)) * 2 = 2 ^ (17 - l) := by
          rw [← pow_succ]; congr 1; omega
        omega
      refine ⟨by simp [octHarvestStep, octAuthSourcesStep],
        by simp [octHarvestStep, octAuthSourcesStep, htab (sibIdx x) hsib],
        by simp only [octHarvestStep, List.mem_singleton, forall_eq]; exact hdiv⟩
  | x :: y :: rest, hlt => by
      have hx : x < 2 ^ (17 - l) := hlt x (List.mem_cons_self ..)
      have hsib : sibIdx x < 2 ^ (17 - l) := sibIdx_lt_two_pow (by omega) hx
      have hdiv : x / 2 < 2 ^ (17 - (l + 1)) := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        have : 2 ^ (17 - (l + 1)) * 2 = 2 ^ (17 - l) := by
          rw [← pow_succ]; congr 1; omega
        omega
      rw [octHarvestStep, octAuthSourcesStep]
      split_ifs with heq
      · have ih := octHarvestStep_eq_sources pos tab g l hl htab rest
          (fun z hz => hlt z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz)))
        refine ⟨by simp [ih.1], by simp [ih.2.1], ?_⟩
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hdiv
        · exact ih.2.2 p hp'
      · have ih := octHarvestStep_eq_sources pos tab g l hl htab (y :: rest)
          (fun z hz => hlt z (List.mem_cons_of_mem x hz))
        refine ⟨by simp [ih.1], by simp [ih.2.1, htab (sibIdx x) hsib], ?_⟩
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hdiv
        · exact ih.2.2 p hp'
termination_by nodes => nodes.length

private theorem octHarvestAux_eq_sources (pos : BitVec 43) (tab : CpTab) (g : Table W3Source)
    (htab : ∀ l < 17, ∀ n < 2 ^ (17 - l), tab.node l n = g (cpNodeSource pos l n)) :
    ∀ (rem l : Nat) (_hbd : l + rem ≤ 17) (nodes : List Nat),
      (∀ x ∈ nodes, x < 2 ^ (17 - l)) →
      octHarvestAux tab rem l nodes = (octAuthSourcesAux pos rem l nodes).map g
  | 0, _, _, _, _ => rfl
  | rem + 1, l, hbd, nodes, hlt => by
      simp only [octHarvestAux, octAuthSourcesAux, List.map_append]
      have hstep := octHarvestStep_eq_sources pos tab g l (by omega) (htab l (by omega)) nodes hlt
      rw [hstep.1, hstep.2.1]
      congr 1
      exact octHarvestAux_eq_sources pos tab g htab rem (l + 1) (by omega) _
        (by rw [← hstep.1]; exact hstep.2.2)

private theorem cpSortedOfFields_lt (idxs : CporsIdx) (hs : CporsH) :
    ∀ f ∈ cpSortedOfFields idxs hs, f / CP_C < 2 ^ 17 := by
  intro f hf
  have hmem : f ∈ List.ofFn (fun j : Fin 9 => (idxs j).toNat * 2 + (if hs j then 1 else 0)) :=
    (List.perm_insertionSort (· ≤ ·) _).subset hf
  rw [List.mem_ofFn] at hmem
  obtain ⟨j, rfl⟩ := hmem
  have hj : (idxs j).toNat < 2 ^ 17 := (idxs j).isLt
  have hdiv : ((idxs j).toNat * 2 + (if hs j then 1 else 0)) / 2 = (idxs j).toNat := by
    cases hs j <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  simpa only [CP_C, hdiv] using hj

private theorem eval_cpSign_planted_aux {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (pos : BitVec 43) (idxs : CporsIdx) (hs : CporsH) (t : Nat) (ht : t = 16) :
    (simulateQ worldOracle (liftM (do
      let (root, tab) ← cpTree pos sk t 0
      pure (root, cpHarvest tab (cpSortedOfFields idxs hs))) : OracleComp World _)).run c =
      pure ((g (.inr (.cpNode pos ⟨16, by decide⟩ ⟨0, by decide⟩)),
        { chain := fun j =>
            let f := (cpSortedOfFields idxs hs).getD j.val 0
            g (cpChainSource pos (f / CP_C) (f % CP_C))
          oct := fun i => ((cpOctSources pos (cpSortedOfFields idxs hs)).map g).getD i.val 0#128 }), c) := by
  have hpow17 : 2 ^ 17 = 2 * (0 + 2 ^ t) := by
    rw [ht, Nat.zero_add, Nat.pow_succ, Nat.mul_comm]
  obtain ⟨tab, htree, hchain, hnode⟩ :=
    eval_cpTree_planted hpl pos t (by omega) 0 (dvd_zero _) (by rw [ht, Nat.zero_add])
  have hroot : g (cpNodeSource pos (t + 1) (0 / 2 ^ t)) =
      g (.inr (.cpNode pos ⟨16, by decide⟩ ⟨0, by decide⟩)) := by
    rw [Nat.zero_div, ht, cpNodeSource_eq_cpNode pos 16 (le_refl 16) 0 (by decide)]
  have htab_node : ∀ l < 17, ∀ n < 2 ^ (17 - l), tab.node l n = g (cpNodeSource pos l n) := by
    intro l hl n hn
    apply hnode l n (by omega) (Nat.zero_le _)
    have hlt : n * 2 ^ l < 2 ^ (17 - l) * 2 ^ l := Nat.mul_lt_mul_of_pos_right hn (Nat.two_pow_pos l)
    have h2 : 2 ^ (17 - l) * 2 ^ l = 2 * (0 + 2 ^ t) := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega : l ≤ 17)]
      exact hpow17
    exact lt_of_lt_of_eq hlt h2
  have hoct : octHarvestAux tab CP_A 0 ((cpSortedOfFields idxs hs).map (· / CP_C)) =
      (cpOctSources pos (cpSortedOfFields idxs hs)).map g := by
    apply octHarvestAux_eq_sources pos tab g htab_node CP_A 0 (by decide)
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    exact cpSortedOfFields_lt idxs hs f hf
  have hch_eq : ∀ j : Fin 9,
      let f := (cpSortedOfFields idxs hs).getD j.val 0
      tab.chain (f / CP_C) (f % CP_C) = g (cpChainSource pos (f / CP_C) (f % CP_C)) := by
    intro j
    dsimp only
    have hlen : (cpSortedOfFields idxs hs).length = 9 := by
      unfold cpSortedOfFields
      rw [List.length_insertionSort, List.length_ofFn]
    have hmem : (cpSortedOfFields idxs hs).getD j.val 0 ∈ cpSortedOfFields idxs hs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem _
    have hlt : (cpSortedOfFields idxs hs).getD j.val 0 / CP_C < 2 * (0 + 2 ^ t) := by
      rw [← hpow17]; exact cpSortedOfFields_lt idxs hs _ hmem
    exact hchain _ _ (Nat.zero_le _) hlt (Nat.mod_lt _ (by decide : 0 < CP_C))
  refine run_world_bind htree ?_
  simp only [liftM_pure, simulateQ_pure, StateT.run_pure, cpHarvest, hroot, hoct]
  congr 1; congr 1; congr 1; congr 1
  funext j
  exact hch_eq j

private theorem eval_cpSign_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (pos : BitVec 43) (idxs : CporsIdx) (hs : CporsH) :
    (simulateQ worldOracle (liftM (cpSign pos (cpSortedOfFields idxs hs) sk) :
      OracleComp World _)).run c =
      pure ((g (.inr (.cpNode pos ⟨16, by decide⟩ ⟨0, by decide⟩)),
        { chain := fun j =>
            let f := (cpSortedOfFields idxs hs).getD j.val 0
            g (cpChainSource pos (f / CP_C) (f % CP_C))
          oct := fun i => ((cpOctSources pos (cpSortedOfFields idxs hs)).map g).getD i.val 0#128 }), c) :=
  eval_cpSign_planted_aux hpl pos idxs hs (CP_HEIGHT - 1) rfl

/-! #### 4b. Planted Evaluation of WOTS+C Chains, Leaves, XMSS Trees & Grinding -/

def wotsNodeSource (wid : W3WotsId) (ch : Fin 20) (k : Nat) (hk : k ≤ 63) : W3Source :=
  if h0 : k = 0 then
    .inl (.wots wid ⟨ch.val / 2, by omega⟩, ch.val % 2 == 1)
  else
    .inr (.chain wid ch ⟨k - 1, by omega⟩)

private theorem wotsNodeSource_sig (wid : W3WotsId) (dig : BitVec 256) (j : Fin 20) :
    wotsNodeSource wid j (wotsDigit dig j).toNat (by have := (wotsDigit dig j).isLt; omega) =
      wotsSigSource wid dig j := rfl

private theorem eval_wotsChainHarvest_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (wid : W3WotsId) (ch : Fin 20) (target : Nat) :
    ∀ (steps start : Nat) (hbd : start + steps ≤ 63) (saved : Bytes 16),
      ∃ hv : Bytes 16,
        (simulateQ worldOracle (liftM (wotsChainHarvest wid.1 wid.2.1.val wid.2.2.val ch.val target
            start steps (g (wotsNodeSource wid ch start (by omega))) saved) :
            OracleComp World _)).run c =
          pure ((g (wotsNodeSource wid ch (start + steps) hbd), hv), c) ∧
        (target < start → hv = saved) ∧
        (start ≤ target → (ht : target ≤ start + steps) →
          hv = g (wotsNodeSource wid ch target (by omega)))
  | 0, start, hbd, saved => by
      let hv := if start == target then g (wotsNodeSource wid ch start (by omega)) else saved
      refine ⟨hv, ?_, ?_, ?_⟩
      · simp [wotsChainHarvest, hv]
      · intro hlt
        have hne : (start == target) = false := beq_false_of_ne (by omega)
        simp [hv, hne]
      · intro h1 h2
        have heq : start = target := by omega
        subst heq; simp [hv]
  | steps + 1, start, hbd, saved => by
      have hst_lt : start < 63 := by omega
      have hstep : (simulateQ worldOracle (liftM (hashChain wid.1 wid.2.1.val wid.2.2.val ch.val start
          (g (wotsNodeSource wid ch start (by omega)))) : OracleComp World _)).run c =
          pure (g (wotsNodeSource wid ch (start + 1) (by omega)), c) := by
        unfold hashChain
        have hq := hpl.site (.chain wid ch ⟨start, hst_lt⟩)
        have hpar : w3QSite (.chain wid ch ⟨start, hst_lt⟩)
            ((w3Parents (.chain wid ch ⟨start, hst_lt⟩)).map g) =
            qChain (layerByte wid.1) (addr48 wid.2.1.val) (addr16 wid.2.2.val) (addr16 ch.val)
              (addr16 start) (g (wotsNodeSource wid ch start (by omega))) := by
          rcases wid with ⟨l, tr, lf⟩
          dsimp only [w3QSite, w3Parents, wotsNodeSource]
          split_ifs with h0 <;> simp
        rw [hpar] at hq
        have hres : g (.inr (.chain wid ch ⟨start, hst_lt⟩)) =
            g (wotsNodeSource wid ch (start + 1) (by omega)) := by
          simp [wotsNodeSource]
        rw [hres] at hq
        exact run_world_map trunc128 (run_world_hashQuery hq) (trunc128_combine128 _ _)
      let saved' := if start == target then g (wotsNodeSource wid ch start (by omega)) else saved
      obtain ⟨hv, hrec, hlt_rec, hin_rec⟩ :=
        eval_wotsChainHarvest_planted hpl wid ch target steps (start + 1) (by omega) saved'
      refine ⟨hv, ?_, ?_, ?_⟩
      · unfold wotsChainHarvest
        refine run_world_bind hstep ?_
        have heq : start + 1 + steps = start + (steps + 1) := by omega
        simpa only [heq, saved'] using hrec
      · intro hlt
        have hne : (start == target) = false := beq_false_of_ne (by omega)
        have := hlt_rec (by omega)
        simpa [saved', hne] using this
      · intro h1 h2
        by_cases heq : target = start
        · subst heq
          have := hlt_rec (by omega)
          simpa [saved'] using this
        · exact hin_rec (by omega) (by omega)

private theorem eval_wotsLeafGen_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (wid : W3WotsId) (hd : Option (Fin 20 → BitVec 6)) :
    ∃ sigVal : Fin 20 → Bytes 16,
      (simulateQ worldOracle (liftM (wotsLeafGen wid.1 wid.2.1.val wid.2.2.val sk hd) :
        OracleComp World _)).run c =
        pure ((g (.inr (.wotsPk wid)), hd.map (fun _ => sigVal)), c) ∧
      (∀ digs, hd = some digs → ∀ j : Fin 20,
        sigVal j = g (wotsNodeSource wid j (digs j).toNat (by have := (digs j).isLt; omega))) := by
  have hloop : ∀ (rem pairIdx : Nat), pairIdx + rem = 10 →
      ∀ (pks sig : Fin 20 → Bytes 16),
        (∀ j : Fin 20, j.val < 2 * pairIdx →
          pks j = g (.inr (.chain wid j ⟨62, by omega⟩)) ∧
          (∀ digs, hd = some digs →
            sig j = g (wotsNodeSource wid j (digs j).toNat (by have := (digs j).isLt; omega)))) →
        ∃ sigOut : Fin 20 → Bytes 16,
          (simulateQ worldOracle (liftM (wotsLeafPairs wid.1 wid.2.1.val wid.2.2.val sk hd
              rem pairIdx pks sig) : OracleComp World _)).run c =
            pure ((fun j : Fin 20 => g (.inr (.chain wid j ⟨62, by omega⟩)), sigOut), c) ∧
          (∀ digs, hd = some digs → ∀ j : Fin 20,
            sigOut j = g (wotsNodeSource wid j (digs j).toNat (by have := (digs j).isLt; omega))) := by
    intro rem
    induction rem with
    | zero =>
        intro pairIdx hsum pks sig hinv
        refine ⟨sig, ?_, fun digs hhd j => (hinv j (by omega)).2 digs hhd⟩
        simp only [wotsLeafPairs, liftM_pure, simulateQ_pure, StateT.run_pure]
        refine congrArg pure (Prod.ext (Prod.ext ?_ rfl) rfl)
        funext j; exact (hinv j (by omega)).1
    | succ rem ih =>
        intro pairIdx hsum pks sig hinv
        have hpr_lt : pairIdx < 10 := by omega
        have hprf : (simulateQ worldOracle (liftM (hashPrf2Wots wid.1 wid.2.1.val wid.2.2.val
            pairIdx sk) : OracleComp World _)).run c =
            pure ((g (.inl (.wots wid ⟨pairIdx, hpr_lt⟩, false)),
                   g (.inl (.wots wid ⟨pairIdx, hpr_lt⟩, true))), c) := by
          unfold hashPrf2Wots
          refine run_world_map splitPrf2 ?_ (splitPrf2_combine128 _ _)
          have hq := hpl.secret (.wots wid ⟨pairIdx, hpr_lt⟩)
          rcases wid with ⟨l, tr, lf⟩
          exact run_world_hashQuery hq
        let ch0 : Fin 20 := ⟨2 * pairIdx, by omega⟩
        let ch1 : Fin 20 := ⟨2 * pairIdx + 1, by omega⟩
        have hs0 : g (.inl (.wots wid ⟨pairIdx, hpr_lt⟩, false)) =
            g (wotsNodeSource wid ch0 0 (by omega)) := by
          simp [wotsNodeSource, ch0, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
        have hs1 : g (.inl (.wots wid ⟨pairIdx, hpr_lt⟩, true)) =
            g (wotsNodeSource wid ch1 0 (by omega)) := by
          have hdiv : (2 * pairIdx + 1) / 2 = pairIdx := by omega
          have hmod : (2 * pairIdx + 1) % 2 = 1 := by omega
          simp [wotsNodeSource, ch1, hdiv, hmod]
        obtain ⟨hv0, hc0, _, hhv0⟩ := eval_wotsChainHarvest_planted hpl wid ch0
          (harvestDigit hd ch0.val) WOTS_MAX_STEP 0 (by decide) 0#128
        obtain ⟨hv1, hc1, _, hhv1⟩ := eval_wotsChainHarvest_planted hpl wid ch1
          (harvestDigit hd ch1.val) WOTS_MAX_STEP 0 (by decide) 0#128
        rw [← hs0] at hc0
        rw [← hs1] at hc1
        let pks' : Fin 20 → Bytes 16 := fun j =>
          if j.val == 2 * pairIdx then g (wotsNodeSource wid ch0 (0 + WOTS_MAX_STEP) (by decide))
          else if j.val == 2 * pairIdx + 1 then g (wotsNodeSource wid ch1 (0 + WOTS_MAX_STEP) (by decide))
          else pks j
        let sig' : Fin 20 → Bytes 16 := fun j =>
          if j.val == 2 * pairIdx then hv0
          else if j.val == 2 * pairIdx + 1 then hv1
          else sig j
        obtain ⟨sigOut, hrec, hsigOut⟩ := ih (pairIdx + 1) (by omega) pks' sig' (by
          intro j hj
          by_cases h0 : j.val = 2 * pairIdx
          · have hjeq : j = ch0 := Fin.ext h0
            subst hjeq
            simp only [pks', sig', ch0, beq_self_eq_true, ↓reduceIte]
            refine ⟨by simp [wotsNodeSource, WOTS_MAX_STEP], fun digs hhd => ?_⟩
            have hd0 : harvestDigit hd ch0.val = (digs ch0).toNat := by
              simp [harvestDigit, hhd, ch0, (show 2 * pairIdx < 20 by omega)]
            have hle := (digs ch0).isLt
            have hbd0 : harvestDigit hd ch0.val ≤ 0 + WOTS_MAX_STEP := by
              rw [hd0]; unfold WOTS_MAX_STEP; omega
            have hres0 := hhv0 (Nat.zero_le _) hbd0
            simp only [hd0] at hres0; exact hres0
          · by_cases h1 : j.val = 2 * pairIdx + 1
            · have hjeq : j = ch1 := Fin.ext h1
              subst hjeq
              have hne0 : (2 * pairIdx + 1 == 2 * pairIdx) = false := beq_false_of_ne (by omega)
              simp only [pks', sig', ch1, hne0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
              refine ⟨by simp [wotsNodeSource, WOTS_MAX_STEP], fun digs hhd => ?_⟩
              have hd1 : harvestDigit hd ch1.val = (digs ch1).toNat := by
                simp [harvestDigit, hhd, ch1, (show 2 * pairIdx + 1 < 20 by omega)]
              have hle := (digs ch1).isLt
              have hbd1 : harvestDigit hd ch1.val ≤ 0 + WOTS_MAX_STEP := by
                rw [hd1]; unfold WOTS_MAX_STEP; omega
              have hres1 := hhv1 (Nat.zero_le _) hbd1
              simp only [hd1] at hres1; exact hres1
            · have hne0 : (j.val == 2 * pairIdx) = false := beq_false_of_ne h0
              have hne1 : (j.val == 2 * pairIdx + 1) = false := beq_false_of_ne h1
              simp only [pks', sig', hne0, hne1, Bool.false_eq_true, ↓reduceIte]
              exact hinv j (by omega))
        refine ⟨sigOut, ?_, hsigOut⟩
        unfold wotsLeafPairs
        exact run_world_bind hprf (run_world_bind hc0 (run_world_bind hc1 hrec))
  obtain ⟨sigOut, hpairs, hsigOut⟩ := hloop WOTS_PAIRS 0 rfl _ _ (fun _ h => by omega)
  have hpk : (simulateQ worldOracle (liftM (hashWotsPk wid.1 wid.2.1.val wid.2.2.val
      (fun j : Fin 20 => g (.inr (.chain wid j ⟨62, by omega⟩)))) : OracleComp World _)).run c =
      pure (g (.inr (.wotsPk wid)), c) := by
    unfold hashWotsPk
    have hq := hpl.site (.wotsPk wid)
    have hpar : w3QSite (.wotsPk wid) ((w3Parents (.wotsPk wid)).map g) =
        qWotsPk (layerByte wid.1) (addr48 wid.2.1.val) (addr16 wid.2.2.val)
          (fun j : Fin 20 => g (.inr (.chain wid j ⟨62, by omega⟩))) := by
      rcases wid with ⟨l, tr, lf⟩
      simp only [w3QSite, w3Parents, List.map_map]
      congr 1; funext j
      exact getD_map_finRange _ 0#128 j
    rw [hpar] at hq
    exact run_world_map trunc128 (run_world_hashQuery hq) (trunc128_combine128 _ _)
  refine ⟨sigOut, ?_, hsigOut⟩
  unfold wotsLeafGen
  refine run_world_bind hpairs (run_world_bind hpk ?_)
  cases hd <;> simp

def xmssNodeSource (l : Fin 5) (tr : W3TreeIdx l) (h startIdx : Nat)
    (hh : h ≤ layerHeight l) (hbd : startIdx + 2 ^ h ≤ 2 ^ layerHeight l) : W3Source :=
  match h with
  | 0 => .inr (.wotsPk ⟨l, tr, ⟨startIdx, by simpa using hbd⟩⟩)
  | h' + 1 =>
      .inr (.xmssNode l tr ⟨h', by omega⟩
        ⟨startIdx / 2 ^ (h' + 1), by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (h' + 1))]
          have hpow : 2 ^ (layerHeight l - 1 - h') * 2 ^ (h' + 1) = 2 ^ layerHeight l := by
            rw [← pow_add]; congr 1; omega
          have hpos := Nat.two_pow_pos (h' + 1)
          rw [hpow]; omega⟩)

private theorem eval_xmssTreeRoot_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (l : Fin 5) (tr : W3TreeIdx l) :
    ∀ (h : Nat) (hh : h ≤ layerHeight l) (startIdx : Nat)
      (_hdvd : 2 ^ h ∣ startIdx) (hbd : startIdx + 2 ^ h ≤ 2 ^ layerHeight l),
      (simulateQ worldOracle (liftM (xmssTreeRoot l tr.val sk h startIdx) :
        OracleComp World _)).run c =
        pure (g (xmssNodeSource l tr h startIdx hh hbd), c)
  | 0, hh, startIdx, _, hbd => by
      have hlf : startIdx < 2 ^ layerHeight l := by simpa using hbd
      obtain ⟨_, hgen, _⟩ := eval_wotsLeafGen_planted hpl ⟨l, tr, ⟨startIdx, hlf⟩⟩ none
      unfold xmssTreeRoot
      exact run_world_map Prod.fst hgen rfl
  | h + 1, hh, startIdx, hdvd, hbd => by
      have hdvdL : 2 ^ h ∣ startIdx := dvd_trans (pow_dvd_pow 2 (Nat.le_succ h)) hdvd
      have hdvdR : 2 ^ h ∣ startIdx + 2 ^ h := dvd_add hdvdL (dvd_refl _)
      have hpow3 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ, Nat.mul_two]
      have hL := eval_xmssTreeRoot_planted hpl l tr h (by omega) startIdx hdvdL (by omega)
      have hR := eval_xmssTreeRoot_planted hpl l tr h (by omega) (startIdx + 2 ^ h) hdvdR (by omega)
      have hidx_lt : startIdx / 2 ^ (h + 1) < 2 ^ (layerHeight l - 1 - h) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (h + 1))]
        have hpow : 2 ^ (layerHeight l - 1 - h) * 2 ^ (h + 1) = 2 ^ layerHeight l := by
          rw [← pow_add]; congr 1; omega
        have hpos := Nat.two_pow_pos (h + 1)
        rw [hpow]; omega
      have hdivL : startIdx / 2 ^ h = 2 * (startIdx / 2 ^ (h + 1)) := by
        obtain ⟨q, rfl⟩ := hdvd
        rw [show 2 ^ (h + 1) * q = 2 ^ h * (2 * q) by rw [pow_succ]; ring]
        rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos h)]
        rw [show 2 ^ h * (2 * q) = 2 ^ (h + 1) * q by rw [pow_succ]; ring]
        rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos (h + 1))]
      have hdivR : (startIdx + 2 ^ h) / 2 ^ h = 2 * (startIdx / 2 ^ (h + 1)) + 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos h), hdivL]
      have hnode : (simulateQ worldOracle (liftM (hashXmssNode l tr.val (h + 1)
          (startIdx / 2 ^ (h + 1))
          (g (xmssNodeSource l tr h startIdx (by omega) (by omega)))
          (g (xmssNodeSource l tr h (startIdx + 2 ^ h) (by omega) (by omega)))) :
          OracleComp World _)).run c =
          pure (g (xmssNodeSource l tr (h + 1) startIdx hh hbd), c) := by
        unfold hashXmssNode
        have hq := hpl.site (.xmssNode l tr ⟨h, by omega⟩ ⟨startIdx / 2 ^ (h + 1), hidx_lt⟩)
        have hpar : w3QSite (.xmssNode l tr ⟨h, by omega⟩ ⟨startIdx / 2 ^ (h + 1), hidx_lt⟩)
            ((w3Parents (.xmssNode l tr ⟨h, by omega⟩ ⟨startIdx / 2 ^ (h + 1), hidx_lt⟩)).map g) =
            qXmssNode (layerByte l) (addr48 tr.val) (addr16 (h + 1)) (addr16 (startIdx / 2 ^ (h + 1)))
              (g (xmssNodeSource l tr h startIdx (by omega) (by omega)))
              (g (xmssNodeSource l tr h (startIdx + 2 ^ h) (by omega) (by omega))) := by
          cases h with
          | zero =>
              dsimp only [w3QSite, w3Parents, xmssNodeSource]
              simp only [↓reduceDIte, List.map_cons, List.map_nil, List.getD_cons_zero,
                List.getD_cons_succ]
              have h0L : 2 * (startIdx / 2 ^ (0 + 1)) = startIdx := by
                simpa [pow_zero] using hdivL.symm
              have h0R : 2 * (startIdx / 2 ^ (0 + 1)) + 1 = startIdx + 2 ^ 0 := by
                simpa [pow_zero] using hdivR.symm
              congr 2
              · exact congrArg (fun x => Sum.inr (W3PublicSite.wotsPk x))
                  (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext h0L))))
              · exact congrArg (fun x => Sum.inr (W3PublicSite.wotsPk x))
                  (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext h0R))))
          | succ h' =>
              dsimp only [w3QSite, w3Parents, xmssNodeSource]
              simp only [Nat.succ_ne_zero, ↓reduceDIte, List.map_cons, List.map_nil,
                List.getD_cons_zero, List.getD_cons_succ]
              congr 2
              · exact congrArg Sum.inr (congrArg (W3PublicSite.xmssNode l tr ⟨h', _⟩) (Fin.ext hdivL.symm))
              · exact congrArg Sum.inr (congrArg (W3PublicSite.xmssNode l tr ⟨h', _⟩) (Fin.ext hdivR.symm))
        rw [hpar] at hq
        exact run_world_map trunc128 (run_world_hashQuery hq) (by simp [xmssNodeSource])
      unfold xmssTreeRoot
      exact run_world_bind hL (run_world_bind hR hnode)

/-- `keygenCore sk` deterministically evaluates to `g w3PkSource` on any planted cache. -/
theorem eval_keygenCore_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c) :
    (simulateQ worldOracle (liftM (keygenCore sk) : OracleComp World PublicKey)).run c =
      pure (g w3PkSource, c) := by
  unfold keygenCore
  have h := eval_xmssTreeRoot_planted hpl (4 : Fin 5) ⟨0, by decide⟩ 8 (by decide) 0
    (dvd_zero _) (by decide)
  simpa [xmssNodeSource, w3PkSource] using h

private theorem eval_xmssTree_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (l : Fin 5) (tr : W3TreeIdx l) (targetLeaf : W3LeafIdx l) (dig : BitVec 256) :
    ∀ (h : Nat) (hh : h ≤ layerHeight l) (startIdx : Nat)
      (_hdvd : 2 ^ h ∣ startIdx) (hbd : startIdx + 2 ^ h ≤ 2 ^ layerHeight l),
      ∃ (auth : Fin h → Bytes 16) (sigOpt : Option (Fin 20 → Bytes 16)),
        (simulateQ worldOracle (liftM (xmssTree l tr.val sk targetLeaf.val (some (wotsDigit dig))
            h startIdx) : OracleComp World _)).run c =
          pure ((g (xmssNodeSource l tr h startIdx hh hbd), auth, sigOpt), c) ∧
        (startIdx ≤ targetLeaf.val → targetLeaf.val < startIdx + 2 ^ h →
          sigOpt = some (fun j => g (wotsSigSource ⟨l, tr, targetLeaf⟩ dig j)) ∧
          ∀ j : Fin h, auth j = g (xmssAuthSource l tr targetLeaf ⟨j.val, by omega⟩))
  | 0, hh, startIdx, _, hbd => by
      have hlf : startIdx < 2 ^ layerHeight l := by simpa using hbd
      let wid : W3WotsId := ⟨l, tr, ⟨startIdx, hlf⟩⟩
      let hd := if startIdx == targetLeaf.val then some (wotsDigit dig) else none
      obtain ⟨sigVal, hgen, hsig⟩ := eval_wotsLeafGen_planted hpl wid hd
      refine ⟨Fin.elim0, hd.map (fun _ => sigVal), ?_, ?_⟩
      · unfold xmssTree
        refine run_world_bind hgen ?_
        simp [xmssNodeSource, wid]
      · intro h1 h2
        have heq : startIdx = targetLeaf.val := by omega
        have hhd : hd = some (wotsDigit dig) := by simp [hd, heq]
        have hlf_eq : (⟨startIdx, hlf⟩ : W3LeafIdx l) = targetLeaf := Fin.ext heq
        refine ⟨?_, fun j => Fin.elim0 j⟩
        simp only [hhd, Option.map_some, Option.some.injEq]
        funext j
        have h1' := hsig (wotsDigit dig) hhd j
        rw [wotsNodeSource_sig] at h1'
        simpa [wid, hlf_eq] using h1'
  | h + 1, hh, startIdx, hdvd, hbd => by
      have hdvdL : 2 ^ h ∣ startIdx := dvd_trans (pow_dvd_pow 2 (Nat.le_succ h)) hdvd
      have hdvdR : 2 ^ h ∣ startIdx + 2 ^ h := dvd_add hdvdL (dvd_refl _)
      have hpow3 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ, Nat.mul_two]
      obtain ⟨lAuth, lSig, hL, hLprop⟩ := eval_xmssTree_planted hpl l tr targetLeaf dig h
        (by omega) startIdx hdvdL (by omega)
      obtain ⟨rAuth, rSig, hR, hRprop⟩ := eval_xmssTree_planted hpl l tr targetLeaf dig h
        (by omega) (startIdx + 2 ^ h) hdvdR (by omega)
      have hidx_lt : startIdx / 2 ^ (h + 1) < 2 ^ (layerHeight l - 1 - h) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (h + 1))]
        have hpow : 2 ^ (layerHeight l - 1 - h) * 2 ^ (h + 1) = 2 ^ layerHeight l := by
          rw [← pow_add]; congr 1; omega
        have hpos := Nat.two_pow_pos (h + 1)
        rw [hpow]; omega
      have hdivL : startIdx / 2 ^ h = 2 * (startIdx / 2 ^ (h + 1)) := by
        obtain ⟨q, rfl⟩ := hdvd
        rw [show 2 ^ (h + 1) * q = 2 ^ h * (2 * q) by rw [pow_succ]; ring]
        rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos h)]
        rw [show 2 ^ h * (2 * q) = 2 ^ (h + 1) * q by rw [pow_succ]; ring]
        rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos (h + 1))]
      have hdivR : (startIdx + 2 ^ h) / 2 ^ h = 2 * (startIdx / 2 ^ (h + 1)) + 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos h), hdivL]
      have hnode : (simulateQ worldOracle (liftM (hashXmssNode l tr.val (h + 1)
          (startIdx / 2 ^ (h + 1))
          (g (xmssNodeSource l tr h startIdx (by omega) (by omega)))
          (g (xmssNodeSource l tr h (startIdx + 2 ^ h) (by omega) (by omega)))) :
          OracleComp World _)).run c =
          pure (g (xmssNodeSource l tr (h + 1) startIdx hh hbd), c) := by
        unfold hashXmssNode
        have hq := hpl.site (.xmssNode l tr ⟨h, by omega⟩ ⟨startIdx / 2 ^ (h + 1), hidx_lt⟩)
        have hpar : w3QSite (.xmssNode l tr ⟨h, by omega⟩ ⟨startIdx / 2 ^ (h + 1), hidx_lt⟩)
            ((w3Parents (.xmssNode l tr ⟨h, by omega⟩ ⟨startIdx / 2 ^ (h + 1), hidx_lt⟩)).map g) =
            qXmssNode (layerByte l) (addr48 tr.val) (addr16 (h + 1)) (addr16 (startIdx / 2 ^ (h + 1)))
              (g (xmssNodeSource l tr h startIdx (by omega) (by omega)))
              (g (xmssNodeSource l tr h (startIdx + 2 ^ h) (by omega) (by omega))) := by
          cases h with
          | zero =>
              dsimp only [w3QSite, w3Parents, xmssNodeSource]
              simp only [↓reduceDIte, List.map_cons, List.map_nil, List.getD_cons_zero,
                List.getD_cons_succ]
              have h0L : 2 * (startIdx / 2 ^ (0 + 1)) = startIdx := by
                simpa [pow_zero] using hdivL.symm
              have h0R : 2 * (startIdx / 2 ^ (0 + 1)) + 1 = startIdx + 2 ^ 0 := by
                simpa [pow_zero] using hdivR.symm
              congr 2
              · exact congrArg (fun x => Sum.inr (W3PublicSite.wotsPk x))
                  (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext h0L))))
              · exact congrArg (fun x => Sum.inr (W3PublicSite.wotsPk x))
                  (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext h0R))))
          | succ h' =>
              dsimp only [w3QSite, w3Parents, xmssNodeSource]
              simp only [Nat.succ_ne_zero, ↓reduceDIte, List.map_cons, List.map_nil,
                List.getD_cons_zero, List.getD_cons_succ]
              congr 2
              · exact congrArg Sum.inr (congrArg (W3PublicSite.xmssNode l tr ⟨h', _⟩) (Fin.ext hdivL.symm))
              · exact congrArg Sum.inr (congrArg (W3PublicSite.xmssNode l tr ⟨h', _⟩) (Fin.ext hdivR.symm))
        rw [hpar] at hq
        exact run_world_map trunc128 (run_world_hashQuery hq) (by simp [xmssNodeSource])
      let inLeft := targetLeaf.val < startIdx + 2 ^ h
      let auth : Fin (h + 1) → Bytes 16 := fun j =>
        if hj : j.val < h then
          (if inLeft then lAuth else rAuth) ⟨j.val, hj⟩
        else
          if inLeft then g (xmssNodeSource l tr h (startIdx + 2 ^ h) (by omega) (by omega))
          else g (xmssNodeSource l tr h startIdx (by omega) (by omega))
      let sigOpt := if inLeft then lSig else rSig
      refine ⟨auth, sigOpt, ?_, ?_⟩
      · unfold xmssTree
        refine run_world_bind hL (run_world_bind hR (run_world_bind hnode ?_))
        simp [auth, sigOpt, inLeft]
      · intro hge hlt
        by_cases hil : targetLeaf.val < startIdx + 2 ^ h
        · have ⟨hsig, hauth⟩ := hLprop hge hil
          refine ⟨by simp [sigOpt, inLeft, hil, hsig], fun j => ?_⟩
          by_cases hj : j.val < h
          · simp only [auth, hj, ↓reduceDIte, inLeft, hil, ↓reduceIte]
            exact hauth ⟨j.val, hj⟩
          · have hj_eq : j.val = h := by omega
            simp only [auth, hj, ↓reduceDIte, inLeft, hil, ↓reduceIte]
            cases h with
            | zero =>
                have hlf_eq : targetLeaf.val = startIdx := by simp only [pow_zero] at hil; omega
                have heven : targetLeaf.val % 2 = 0 := by
                  obtain ⟨q, hq⟩ := hdvd; simp only [Nat.zero_add, pow_one] at hq; omega
                dsimp only [xmssAuthSource, xmssNodeSource]
                rw [dif_pos hj_eq]
                exact congrArg (fun x => g (.inr (.wotsPk x)))
                  (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext (by
                    dsimp only; rw [heven]; simp [hlf_eq])))))
            | succ h' =>
                dsimp only [xmssAuthSource, xmssNodeSource]
                rw [dif_neg (by omega)]
                have hnode_eq : targetLeaf.val / 2 ^ (h' + 1) = startIdx / 2 ^ (h' + 1) := by
                  obtain ⟨q, rfl⟩ := hdvd
                  have hmul : 2 ^ (h' + 1 + 1) * q = 2 ^ (h' + 1) * (2 * q) := by rw [pow_succ]; ring
                  have hlo : (2 * q) * 2 ^ (h' + 1) ≤ targetLeaf.val := by rw [Nat.mul_comm, ← hmul]; exact hge
                  have hhi : targetLeaf.val < (2 * q + 1) * 2 ^ (h' + 1) := by
                    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 * q), ← hmul]; exact hil
                  have h1 : targetLeaf.val / 2 ^ (h' + 1) = 2 * q := Nat.div_eq_of_lt_le hlo hhi
                  have h2 : (2 ^ (h' + 1 + 1) * q) / 2 ^ (h' + 1) = 2 * q := by
                    rw [hmul]; exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos (h' + 1))
                  omega
                have heven : (targetLeaf.val / 2 ^ (h' + 1)) % 2 = 0 := by
                  rw [hnode_eq, hdivL]; omega
                congr 1; congr 1
                have : ∀ (a b : Fin (layerHeight l)) (ha : a = b)
                    (x : Fin (2 ^ (layerHeight l - 1 - a.val))) (y : Fin (2 ^ (layerHeight l - 1 - b.val))),
                    x.val = y.val → W3PublicSite.xmssNode l tr a x = W3PublicSite.xmssNode l tr b y := by
                  rintro a _ rfl x y hxy; exact congrArg _ (Fin.ext hxy)
                apply this _ _ (Fin.ext (by simp [hj_eq]))
                dsimp only; rw [hj_eq, heven]; simp only [beq_self_eq_true, ↓reduceIte, hnode_eq, hdivL, hdivR]
        · have ⟨hsig, hauth⟩ := hRprop (by omega) (by omega)
          refine ⟨by simp [sigOpt, inLeft, hil, hsig], fun j => ?_⟩
          by_cases hj : j.val < h
          · simp only [auth, hj, ↓reduceDIte, inLeft, hil, ↓reduceIte]
            exact hauth ⟨j.val, hj⟩
          · have hj_eq : j.val = h := by omega
            simp only [auth, hj, ↓reduceDIte, inLeft, hil, ↓reduceIte]
            cases h with
            | zero =>
                have hlf_eq : targetLeaf.val = startIdx + 1 := by simp only [pow_zero] at hil hlt; omega
                have hodd : (targetLeaf.val % 2 == 0) = false := by
                  obtain ⟨q, hq⟩ := hdvd; simp only [Nat.zero_add, pow_one] at hq
                  exact beq_false_of_ne (by omega)
                dsimp only [xmssAuthSource, xmssNodeSource]
                rw [dif_pos hj_eq]
                exact congrArg (fun x => g (.inr (.wotsPk x)))
                  (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext (by
                    dsimp only; rw [hodd]; simp [hlf_eq])))))
            | succ h' =>
                dsimp only [xmssAuthSource, xmssNodeSource]
                rw [dif_neg (by omega)]
                have hnode_eq : targetLeaf.val / 2 ^ (h' + 1) = (startIdx + 2 ^ (h' + 1)) / 2 ^ (h' + 1) := by
                  obtain ⟨q, rfl⟩ := hdvd
                  have hmul : 2 ^ (h' + 1 + 1) * q = 2 ^ (h' + 1) * (2 * q) := by rw [pow_succ]; ring
                  have hlo : (2 * q + 1) * 2 ^ (h' + 1) ≤ targetLeaf.val := by
                    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 * q), ← hmul]; omega
                  have hhi : targetLeaf.val < (2 * q + 1 + 1) * 2 ^ (h' + 1) := by
                    have : (2 * q + 1 + 1) * 2 ^ (h' + 1) = 2 ^ (h' + 1 + 1) * q + 2 ^ (h' + 1 + 1) := by
                      rw [pow_succ]; ring
                    omega
                  have h1 : targetLeaf.val / 2 ^ (h' + 1) = 2 * q + 1 := Nat.div_eq_of_lt_le hlo hhi
                  have h2 : (2 ^ (h' + 1 + 1) * q + 2 ^ (h' + 1)) / 2 ^ (h' + 1) = 2 * q + 1 := by
                    rw [Nat.add_div_right _ (Nat.two_pow_pos (h' + 1)), hmul,
                      Nat.mul_div_cancel_left _ (Nat.two_pow_pos (h' + 1))]
                  omega
                have hodd : ((targetLeaf.val / 2 ^ (h' + 1)) % 2 == 0) = false := by
                  rw [hnode_eq, hdivR]; exact beq_false_of_ne (by omega)
                congr 1; congr 1
                have : ∀ (a b : Fin (layerHeight l)) (ha : a = b)
                    (x : Fin (2 ^ (layerHeight l - 1 - a.val))) (y : Fin (2 ^ (layerHeight l - 1 - b.val))),
                    x.val = y.val → W3PublicSite.xmssNode l tr a x = W3PublicSite.xmssNode l tr b y := by
                  rintro a _ rfl x y hxy; exact congrArg _ (Fin.ext hxy)
                apply this _ _ (Fin.ext (by simp [hj_eq]))
                dsimp only; rw [hj_eq, hodd]
                simp only [Bool.false_eq_true, ↓reduceIte, hnode_eq, hdivR, hdivL, Nat.add_sub_cancel]

private theorem eval_wotsGrindLoop_planted {c : QueryCache HashSpec} (wid : W3WotsId)
    (msgRoot : Bytes 16) (rem : Nat) :
    ∀ (ctr : Nat) (ys : List (BitVec 256)),
      ValidWotsPrefixAux rem ys →
      (∀ (k : Nat) (z : BitVec 256), ys[k]? = some z →
        c (w3QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + k))) = some z) →
      (simulateQ worldOracle (liftM (wotsGrindLoop wid.1 wid.2.1.val wid.2.2.val msgRoot rem ctr) :
        OracleComp World _)).run c =
        pure ((match ys.getLast? with
               | some dig => if wotsDigestGood dig then some (BitVec.ofNat 24 (ctr + (ys.length - 1)), dig) else none
               | none => none,
               ys.length), c) := by
  induction rem with
  | zero =>
      intro ctr ys hval _
      subst hval; simp [wotsGrindLoop]
  | succ rem ih =>
      intro ctr ys hval hcache
      cases ys with
      | nil => exact False.elim hval
      | cons y tl =>
          have hq : c (w3QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) = some y :=
            cache_eq_of_arg c (fun n => w3QDigestC wid msgRoot (BitVec.ofNat 24 n))
              (Nat.add_zero ctr).symm (hcache 0 y (by simp))
          have hstep : (simulateQ worldOracle (liftM (hashDigestC wid.1 wid.2.1.val wid.2.2.val msgRoot
              (BitVec.ofNat 24 ctr)) : OracleComp World _)).run c = pure (y, c) :=
            run_world_hashQuery hq
          unfold wotsGrindLoop
          refine run_world_bind hstep ?_
          dsimp only [ValidWotsPrefixAux] at hval
          split_ifs at hval with hg
          · subst hval
            simp only [hg, ↓reduceIte, List.getLast?_singleton, List.length_singleton, Nat.sub_self,
              Nat.add_zero, liftM_pure, simulateQ_pure, StateT.run_pure]
          · simp only [hg, Bool.false_eq_true, ↓reduceIte]
            have hcache' : ∀ (k : Nat) (z : BitVec 256), tl[k]? = some z →
                c (w3QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + 1 + k))) = some z := by
              intro k z hk
              exact cache_eq_of_arg c (fun n => w3QDigestC wid msgRoot (BitVec.ofNat 24 n))
                (by omega) (hcache (k + 1) z (by rw [List.getElem?_cons_succ]; exact hk))
            refine run_world_bind (ih (ctr + 1) tl hval hcache') ?_
            cases rem with
            | zero =>
                subst hval
                simp only [hg, Bool.false_eq_true, ↓reduceIte, List.getLast?_singleton,
                  List.getLast?_nil, List.length_nil, List.length_singleton, Nat.zero_add,
                  liftM_pure, simulateQ_pure, StateT.run_pure]
            | succ rem' =>
                have hne : tl ≠ [] := ValidWotsPrefixAux.ne_nil (Nat.succ_pos _) hval
                rw [List.getLast?_cons_of_ne_nil hne]
                have hpos : 0 < tl.length := List.length_pos_iff.mpr hne
                have hctr_eq : ctr + 1 + (tl.length - 1) = ctr + ((y :: tl).length - 1) := by
                  simp only [List.length_cons]; omega
                simp only [hctr_eq, List.length_cons, liftM_pure, simulateQ_pure, StateT.run_pure]

private theorem eval_htLayerSign_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (pos : BitVec 43) (l : Fin 5) :
    ∃ n : Nat,
      (simulateQ worldOracle (liftM (htLayerSign l (layerHeight l) (layerTreeIdx pos l)
          (layerLeafIdx pos l) sk (g (w3ChildRoot (layerWotsId pos l)))) : OracleComp World _)).run c =
        pure (((wotsAcceptOfPrefix (wp (layerWotsId pos l))).map fun ⟨ctr, dig⟩ =>
          (g (.inr (.xmssNode l ⟨layerTreeIdx pos l, layerTreeIdx_lt pos l⟩
              ⟨layerHeight l - 1, by fin_cases l <;> decide⟩ ⟨0, by simp⟩)),
           ⟨ctr, fun j => g (wotsSigSource (layerWotsId pos l) dig j),
                 fun j => g (xmssAuthSource l ⟨layerTreeIdx pos l, layerTreeIdx_lt pos l⟩
                   ⟨layerLeafIdx pos l, layerLeafIdx_lt pos l⟩ j)⟩), n), c) := by
  let tr : W3TreeIdx l := ⟨layerTreeIdx pos l, layerTreeIdx_lt pos l⟩
  let lf : W3LeafIdx l := ⟨layerLeafIdx pos l, layerLeafIdx_lt pos l⟩
  let wid : W3WotsId := layerWotsId pos l
  let rootSrc : W3Source :=
    .inr (.xmssNode l tr ⟨layerHeight l - 1, by fin_cases l <;> decide⟩ ⟨0, by simp⟩)
  have hgrind : (simulateQ worldOracle (liftM (wotsGrind l tr.val lf.val
      (g (w3ChildRoot wid))) : OracleComp World _)).run c =
      pure ((wotsAcceptOfPrefix (wp wid), (wp wid).length), c) := by
    unfold wotsGrind
    have h0 := eval_wotsGrindLoop_planted wid (g (w3ChildRoot wid)) T_WOTS 0 (wp wid)
      (hwp wid) (fun k y hk =>
        cache_eq_of_arg c (fun n => w3QDigestC wid (g (w3ChildRoot wid)) (BitVec.ofNat 24 n))
          (Nat.zero_add k) (hpl.digestC wid k y hk))
    have hacc : (match (wp wid).getLast? with
        | some dig => if wotsDigestGood dig then some (BitVec.ofNat 24 (0 + ((wp wid).length - 1)), dig) else none
        | none => none) = wotsAcceptOfPrefix (wp wid) := by
      unfold wotsAcceptOfPrefix; cases (wp wid).getLast? <;> simp
    rwa [hacc] at h0
  cases hopt : wotsAcceptOfPrefix (wp wid) with
  | none =>
      refine ⟨(wp wid).length, ?_⟩
      unfold htLayerSign
      refine run_world_bind hgrind ?_
      simp [hopt]
  | some p =>
      rcases p with ⟨ctr, dig⟩
      refine ⟨(wp wid).length + xmssTreeCompressions (layerHeight l), ?_⟩
      have hpos_h : 0 < layerHeight l := by fin_cases l <;> decide
      obtain ⟨auth, sigOpt, hxmss, hprop⟩ := eval_xmssTree_planted hpl l tr lf dig
        (layerHeight l) (le_refl _) 0 (dvd_zero _) (by simp)
      have ⟨hsig, hauth⟩ := hprop (Nat.zero_le _) (by rw [Nat.zero_add]; exact lf.isLt)
      unfold htLayerSign
      refine run_world_bind hgrind ?_
      simp only [hopt]
      refine run_world_bind hxmss ?_
      simp only [hsig, Option.getD_some, Option.map_some, liftM_pure, simulateQ_pure, StateT.run_pure]
      have hroot : xmssNodeSource l tr (layerHeight l) 0 (le_refl _) (by simp) = rootSrc := by
        fin_cases l <;> rfl
      have hauth_eq : auth = fun j => g (xmssAuthSource l tr lf j) := funext fun j => hauth j
      rw [hroot, hauth_eq]; rfl

private theorem childRoot_layer0 (pos : BitVec 43) :
    w3ChildRoot (layerWotsId pos (0 : Fin 5)) = .inr (.cpNode pos ⟨16, by decide⟩ ⟨0, by decide⟩) := by
  dsimp only [layerWotsId, w3ChildRoot]
  exact congrArg (fun x => Sum.inr (W3PublicSite.cpNode x ⟨16, by decide⟩ ⟨0, by decide⟩))
    (w3PosOfWots0_pos pos)

private theorem childRoot_layer1 (pos : BitVec 43) :
    w3ChildRoot (layerWotsId pos (1 : Fin 5)) =
      .inr (.xmssNode (0 : Fin 5) ⟨layerTreeIdx pos (0 : Fin 5), layerTreeIdx_lt pos (0 : Fin 5)⟩
        ⟨layerHeight (0 : Fin 5) - 1, by decide⟩ ⟨0, by simp⟩) := by
  dsimp only [layerWotsId, w3ChildRoot]; congr 1; congr 1
  exact Fin.ext (w3ChildTreeIdx_pos pos ⟨0, by omega⟩)

private theorem childRoot_layer2 (pos : BitVec 43) :
    w3ChildRoot (layerWotsId pos (2 : Fin 5)) =
      .inr (.xmssNode (1 : Fin 5) ⟨layerTreeIdx pos (1 : Fin 5), layerTreeIdx_lt pos (1 : Fin 5)⟩
        ⟨layerHeight (1 : Fin 5) - 1, by decide⟩ ⟨0, by simp⟩) := by
  dsimp only [layerWotsId, w3ChildRoot]; congr 1; congr 1
  exact Fin.ext (w3ChildTreeIdx_pos pos ⟨1, by omega⟩)

private theorem childRoot_layer3 (pos : BitVec 43) :
    w3ChildRoot (layerWotsId pos (3 : Fin 5)) =
      .inr (.xmssNode (2 : Fin 5) ⟨layerTreeIdx pos (2 : Fin 5), layerTreeIdx_lt pos (2 : Fin 5)⟩
        ⟨layerHeight (2 : Fin 5) - 1, by decide⟩ ⟨0, by simp⟩) := by
  dsimp only [layerWotsId, w3ChildRoot]; congr 1; congr 1
  exact Fin.ext (w3ChildTreeIdx_pos pos ⟨2, by omega⟩)

private theorem childRoot_layer4 (pos : BitVec 43) :
    w3ChildRoot (layerWotsId pos (4 : Fin 5)) =
      .inr (.xmssNode (3 : Fin 5) ⟨layerTreeIdx pos (3 : Fin 5), layerTreeIdx_lt pos (3 : Fin 5)⟩
        ⟨layerHeight (3 : Fin 5) - 1, by decide⟩ ⟨0, by simp⟩) := by
  dsimp only [layerWotsId, w3ChildRoot]; congr 1; congr 1
  exact Fin.ext (w3ChildTreeIdx_pos pos ⟨3, by omega⟩)

/-- `signBodyCore` deterministically evaluates to `(w3SignBodyPlan wp pos idxs r powCtr).map (·.2 g)`
on any planted cache, without touching or mutating the cache! -/
theorem eval_signBodyCore_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (pos : Pos) (idxs : CporsIdx) (hs : CporsH)
    (r : BitVec 132) (powCtr : BitVec 28) :
    (simulateQ worldOracle (liftM (signBodyCore sk pos idxs hs r powCtr) :
      OracleComp World (Option (Bytes SIG_BYTES)))).run c =
      pure ((w3SignBodyPlan wp pos idxs hs r powCtr).map (fun p => p.2 g), c) := by
  obtain ⟨n0, h0⟩ := eval_htLayerSign_planted hpl hwp pos (0 : Fin 5)
  obtain ⟨n1, h1⟩ := eval_htLayerSign_planted hpl hwp pos (1 : Fin 5)
  obtain ⟨n2, h2⟩ := eval_htLayerSign_planted hpl hwp pos (2 : Fin 5)
  obtain ⟨n3, h3⟩ := eval_htLayerSign_planted hpl hwp pos (3 : Fin 5)
  obtain ⟨n4, h4⟩ := eval_htLayerSign_planted hpl hwp pos (4 : Fin 5)
  rw [childRoot_layer0] at h0
  rw [childRoot_layer1] at h1
  rw [childRoot_layer2] at h2
  rw [childRoot_layer3] at h3
  rw [childRoot_layer4] at h4
  unfold signBodyCore
  refine run_world_bind (eval_cpSign_planted hpl pos idxs hs) ?_
  unfold htSign
  have hht : ∃ tot : Nat,
      (simulateQ worldOracle (liftM (htSign sk pos (g (.inr (.cpNode pos ⟨16, by decide⟩ ⟨0, by decide⟩)))) :
        OracleComp World _)).run c =
        pure ((do
          let (c0, d0) ← wotsAcceptOfPrefix (wp (layerWotsId pos 0))
          let (c1, d1) ← wotsAcceptOfPrefix (wp (layerWotsId pos 1))
          let (c2, d2) ← wotsAcceptOfPrefix (wp (layerWotsId pos 2))
          let (c3, d3) ← wotsAcceptOfPrefix (wp (layerWotsId pos 3))
          let (c4, d4) ← wotsAcceptOfPrefix (wp (layerWotsId pos 4))
          let mkLayer (l : Fin 5) (ctr : Bytes 3) (dig : BitVec 256) : LayerSig (layerHeight l) :=
            ⟨ctr, fun j => g (wotsSigSource (layerWotsId pos l) dig j),
                  fun j => g (xmssAuthSource l (layerWotsId pos l).2.1 (layerWotsId pos l).2.2 j)⟩
          pure (HtSig.mk (mkLayer 0 c0 d0) (mkLayer 1 c1 d1) (mkLayer 2 c2 d2)
            (mkLayer 3 c3 d3) (mkLayer 4 c4 d4)), tot), c) := by
    unfold htSign
    cases hopt0 : wotsAcceptOfPrefix (wp (layerWotsId pos 0)) with
    | none =>
        refine ⟨n0, run_world_bind h0 ?_⟩
        simp [hopt0]
    | some p0 =>
        rcases p0 with ⟨c0, d0⟩
        cases hopt1 : wotsAcceptOfPrefix (wp (layerWotsId pos 1)) with
        | none =>
            refine ⟨n0 + n1, run_world_bind h0 ?_⟩
            simp only [hopt0, Option.map_some]
            refine run_world_bind h1 ?_
            simp [hopt1]
        | some p1 =>
            rcases p1 with ⟨c1, d1⟩
            cases hopt2 : wotsAcceptOfPrefix (wp (layerWotsId pos 2)) with
            | none =>
                refine ⟨n0 + n1 + n2, run_world_bind h0 ?_⟩
                simp only [hopt0, Option.map_some]
                refine run_world_bind h1 ?_
                simp only [hopt1, Option.map_some]
                refine run_world_bind h2 ?_
                simp [hopt2]
            | some p2 =>
                rcases p2 with ⟨c2, d2⟩
                cases hopt3 : wotsAcceptOfPrefix (wp (layerWotsId pos 3)) with
                | none =>
                    refine ⟨n0 + n1 + n2 + n3, run_world_bind h0 ?_⟩
                    simp only [hopt0, Option.map_some]
                    refine run_world_bind h1 ?_
                    simp only [hopt1, Option.map_some]
                    refine run_world_bind h2 ?_
                    simp only [hopt2, Option.map_some]
                    refine run_world_bind h3 ?_
                    simp [hopt3]
                | some p3 =>
                    rcases p3 with ⟨c3, d3⟩
                    cases hopt4 : wotsAcceptOfPrefix (wp (layerWotsId pos 4)) with
                    | none =>
                        refine ⟨n0 + n1 + n2 + n3 + n4, run_world_bind h0 ?_⟩
                        simp only [hopt0, Option.map_some]
                        refine run_world_bind h1 ?_
                        simp only [hopt1, Option.map_some]
                        refine run_world_bind h2 ?_
                        simp only [hopt2, Option.map_some]
                        refine run_world_bind h3 ?_
                        simp only [hopt3, Option.map_some]
                        refine run_world_bind h4 ?_
                        simp [hopt4]
                    | some p4 =>
                        rcases p4 with ⟨c4, d4⟩
                        refine ⟨n0 + n1 + n2 + n3 + n4, run_world_bind h0 ?_⟩
                        simp only [hopt0, Option.map_some]
                        refine run_world_bind h1 ?_
                        simp only [hopt1, Option.map_some]
                        refine run_world_bind h2 ?_
                        simp only [hopt2, Option.map_some]
                        refine run_world_bind h3 ?_
                        simp only [hopt3, Option.map_some]
                        refine run_world_bind h4 ?_
                        simp only [hopt4, Option.map_some, liftM_pure, simulateQ_pure, StateT.run_pure]
                        rfl
  obtain ⟨tot, hht_eval⟩ := hht
  unfold htSign at hht_eval
  refine run_world_bind hht_eval ?_
  unfold w3SignBodyPlan
  cases hw0 : wotsAcceptOfPrefix (wp (layerWotsId pos 0)) with
  | none => simp [hw0]
  | some p0 =>
    rcases p0 with ⟨c0, d0⟩
    cases hw1 : wotsAcceptOfPrefix (wp (layerWotsId pos 1)) with
    | none => simp [hw0, hw1]
    | some p1 =>
      rcases p1 with ⟨c1, d1⟩
      cases hw2 : wotsAcceptOfPrefix (wp (layerWotsId pos 2)) with
      | none => simp [hw0, hw1, hw2]
      | some p2 =>
        rcases p2 with ⟨c2, d2⟩
        cases hw3 : wotsAcceptOfPrefix (wp (layerWotsId pos 3)) with
        | none => simp [hw0, hw1, hw2, hw3]
        | some p3 =>
          rcases p3 with ⟨c3, d3⟩
          cases hw4 : wotsAcceptOfPrefix (wp (layerWotsId pos 4)) with
          | none => simp [hw0, hw1, hw2, hw3, hw4]
          | some p4 =>
            rcases p4 with ⟨c4, d4⟩
            simp [hw0, hw1, hw2, hw3, hw4]

end ShrincsGolfCandidate.W3.Sec.Preplant

#print axioms ShrincsGolfCandidate.W3.Sec.Preplant.evalSPMF_planted_eq_empty
#print axioms ShrincsGolfCandidate.W3.Sec.Preplant.evalSPMF_tapeWorld_eq_world
#print axioms ShrincsGolfCandidate.W3.Sec.Preplant.evalSPMF_planted_tapeWorld_eq_world
#print axioms ShrincsGolfCandidate.W3.Sec.Preplant.eval_keygenCore_planted
#print axioms ShrincsGolfCandidate.W3.Sec.Preplant.eval_signBodyCore_planted

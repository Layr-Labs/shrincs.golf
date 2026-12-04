import ShrincsGolfCandidate.W2.Sec.SpecModel

/-!
# Wave 2 Lazy-RO Pre-Planting, Digest Tape Pre-Sampling & Planted Evaluation

This module bridges the real `worldOracle` running `w2Expand sk` on `exposedGame adversary`
from an empty cache to the pre-planted, tape-pre-sampled `tapeWorldStep sk`:

1. `w2RestLaw` and `w2MkEnv` sample `(hi, wp)` independently of `(sk, g, tape)`, where
   `wp wid` is a bounded stopping prefix (`≤ T_WOTS`) of uniform 256-bit WOTS+C digests.
2. `plantedCache sk g hi wp` pre-plants all secret PRF2 queries, all acyclic public-circuit
   queries (`siteOrd`, ordered by `siteRank`), and every WOTS+C grinding prefix `wp wid`.
   `evalSPMF_planted_eq_empty` proves this preserves the exact `evalSPMF` of `worldOracle`.
3. `tapeWorldStep sk` pops `(pos, idxs)` rows from `tape` on uncached accepting honest PoW
   trials; `evalSPMF_tapeWorld_eq_world` proves exact `evalSPMF` equivalence.
4. `eval_keygenCore_planted` and `eval_signBodyCore_planted` prove that on any cache
   extending `plantedCache`, `keygenCore` and `signBodyCore` evaluate deterministically to
   `g w2PkSource` and `(w2SignBodyPlan wp pos idxs r powCtr).map (·.2 g)` without mutating
   the cache — keeping tree heights and `T_WOTS` completely symbolic.
-/

namespace ShrincsGolfCandidate.W2.Sec.Preplant

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Sec.Occupancy
open ShrincsGolfCandidate.W2.Sec.FtsCoverage
open ShrincsGolfCandidate.W2.Sec.WotsC
open ShrincsGolfCandidate.W2.Sec.Advance
open ShrincsGolfCandidate.W2.Sec.BlindCore
open ShrincsGolfCandidate.W2.Sec.Circuit
open ShrincsGolfCandidate.W2.Sec.BlindScheme
open ShrincsGolfCandidate.W2.Sec.BlindReduction
open ShrincsGolfCandidate.W2.Sec.SpecModel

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

/-! ### 1. Auxiliary Samplers (`W2AuxRest`, `sampleWotsPrefix`, `w2RestLaw`, `w2MkEnv`) -/

abbrev W2AuxRest := (W2PublicSite → BitVec 128) × (W2WotsId → List (BitVec 256))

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

noncomputable def wotsIdList : List W2WotsId :=
  (Finset.univ : Finset W2WotsId).toList

theorem wotsIdList_nodup : wotsIdList.Nodup :=
  Finset.nodup_toList _

theorem mem_wotsIdList (w : W2WotsId) : w ∈ wotsIdList := mem_univ_toList w

noncomputable def sampleWotsTableAux : List W2WotsId → ProbComp (W2WotsId → List (BitVec 256))
  | [] => pure (fun _ => [])
  | w :: ws => do
      let ys ← sampleWotsPrefix
      let rest ← sampleWotsTableAux ws
      pure (Function.update rest w ys)

noncomputable def sampleWotsTable : ProbComp (W2WotsId → List (BitVec 256)) :=
  sampleWotsTableAux wotsIdList

theorem mem_support_sampleWotsTableAux :
    ∀ (ws : List W2WotsId) (wp : W2WotsId → List (BitVec 256)),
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

theorem mem_support_sampleWotsTable {wp : W2WotsId → List (BitVec 256)}
    (h : wp ∈ support sampleWotsTable) (w : W2WotsId) : ValidWotsPrefix (wp w) :=
  mem_support_sampleWotsTableAux wotsIdList wp h w (mem_wotsIdList w)

noncomputable def w2RestLaw : ProbComp W2AuxRest := do
  let hi ← ($ᵗ (W2PublicSite → BitVec 128) : ProbComp (W2PublicSite → BitVec 128))
  let wp ← sampleWotsTable
  pure (hi, wp)

set_option linter.constructorNameAsVariable false in
theorem mem_support_w2RestLaw {rest : W2AuxRest} (h : rest ∈ support w2RestLaw) (w : W2WotsId) :
    ValidWotsPrefix (rest.2 w) := by
  simp only [w2RestLaw, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨_, _, wp, hwp, rfl⟩ := h
  exact mem_support_sampleWotsTable hwp w

def wotsTargetOfPrefix (ys : List (BitVec 256)) : BitVec 128 :=
  match wotsAcceptOfPrefix ys with
  | some (_, dig) => (digestCProjOfSplit w2SplitDigestC).proj dig
  | none => 0#128

def w2MkEnv (t : DigestTape) (rest : W2AuxRest) : BlindConfig.AuxEnv w2Config where
  hi := rest.1
  wotsPrefix := rest.2
  wotsTarget := fun wid => wotsTargetOfPrefix (rest.2 wid)
  tape := t

theorem w2MkEnv_tape (t : DigestTape) (rest : W2AuxRest) :
    (w2MkEnv t rest).tape = t := rfl

/-! ### 2. Topological Order, Planted Cache & Exact Pre-Planting Equality -/

@[simp] theorem trunc128_combine128 (lo hi : BitVec 128) :
    trunc128 (BlindConfig.combine128 lo hi) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [trunc128, BlindConfig.combine128, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append]
  by_cases h : i < 128 <;> simp [h]

@[simp] theorem splitPrf2_combine128 (lo hi : BitVec 128) :
    splitPrf2 (BlindConfig.combine128 lo hi) = (lo, hi) := by
  apply Prod.ext
  · exact trunc128_combine128 lo hi
  · apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [splitPrf2, BlindConfig.combine128, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
      BitVec.getLsbD_append]
    by_cases h : i < 128
    · have h1 : ¬ (128 + i < 128) := by omega
      have h2 : 128 + i - 128 = i := by omega
      simp [h, h1, h2]
    · simp [h]

theorem siteRank_lt_73 (v : W2PublicSite) : siteRank v < 73 := by
  cases v with
  | forsLeaf _ _ _ => simp [siteRank]
  | forsNode _ _ lvl _ => simp [siteRank]; omega
  | forsRoots _ => simp [siteRank]
  | chain _ _ st => simp [siteRank]; omega
  | wotsPk _ => simp [siteRank]
  | xmssNode l _ lvl _ =>
      have hl : layerHeight l ≤ 9 := by fin_cases l <;> decide
      have hlv := lvl.isLt
      simp only [siteRank]; omega

noncomputable def secretOrd : List W2SecretPair :=
  (Finset.univ : Finset W2SecretPair).toList

theorem secretOrd_nodup : secretOrd.Nodup := Finset.nodup_toList _
theorem mem_secretOrd (sp : W2SecretPair) : sp ∈ secretOrd := mem_univ_toList sp

noncomputable def rankShell (r : Nat) : List W2PublicSite :=
  ((Finset.univ : Finset W2PublicSite).filter (fun v => siteRank v = r)).toList

theorem mem_rankShell_iff {r : Nat} {v : W2PublicSite} : v ∈ rankShell r ↔ siteRank v = r := by
  simp [rankShell]

noncomputable def siteOrd : List W2PublicSite :=
  (List.range 73).flatMap rankShell

theorem mem_siteOrd (v : W2PublicSite) : v ∈ siteOrd := by
  simp only [siteOrd, List.mem_flatMap, List.mem_range, mem_rankShell_iff]
  exact ⟨siteRank v, siteRank_lt_73 v, rfl⟩

theorem siteOrd_nodup : siteOrd.Nodup := by
  unfold siteOrd
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => Finset.nodup_toList _, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := 73))
  intro r₁ r₂ _ _ hne v hv₁ hv₂
  rw [mem_rankShell_iff] at hv₁ hv₂
  exact hne (hv₁.symm.trans hv₂)

/-- `siteOrd` is monotonically non-decreasing in `siteRank`. -/
theorem siteRank_le_of_split {v u : W2PublicSite} {pre suf : List W2PublicSite}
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
  have hp := hpair (List.range 73) (List.pairwise_lt_range (n := 73))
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
def insertWotsPrefix (wid : W2WotsId) (msgRoot : Bytes 16) :
    Nat → List (BitVec 256) → QueryCache HashSpec → QueryCache HashSpec
  | _, [], σ => σ
  | ctr, y :: ys, σ =>
      insertWotsPrefix wid msgRoot (ctr + 1) ys
        (σ.cacheQuery (w2QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) y)

theorem insertWotsPrefix_apply_of_getElem? (wid : W2WotsId) (msgRoot : Bytes 16) :
    ∀ (ctr : Nat) (ys : List (BitVec 256)) (σ : QueryCache HashSpec),
      ctr + ys.length ≤ T_WOTS →
      ∀ {k : Nat} {y : BitVec 256}, ys[k]? = some y →
        insertWotsPrefix wid msgRoot ctr ys σ (w2QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + k))) =
          some y
  | _, [], _, _, _, _, hk => by simp at hk
  | ctr, a :: ys, σ, hlen, 0, y, hk => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp only [insertWotsPrefix, Nat.add_zero]
      have hkeep : ∀ (c' : Nat) (l : List (BitVec 256)) (τ : QueryCache HashSpec),
          ctr < c' → c' + l.length ≤ T_WOTS →
          insertWotsPrefix wid msgRoot c' l τ (w2QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) =
            τ (w2QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) := by
        intro c' l
        induction l generalizing c' with
        | nil => intro _ _ _; rfl
        | cons b bs ih =>
            intro τ hlt hbd
            simp only [insertWotsPrefix]
            rw [ih (c' + 1) _ (by omega) (by simp only [List.length_cons] at hbd; omega)]
            refine QueryCache.cacheQuery_of_ne _ _ ?_
            intro heq
            have hctr := (w2QDigestC_inj.mp heq).2.2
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

theorem insertWotsPrefix_apply_of_ne (wid : W2WotsId) (msgRoot : Bytes 16) :
    ∀ (ctr : Nat) (ys : List (BitVec 256)) (σ : QueryCache HashSpec) {q : Query},
      (∀ k < ys.length, q ≠ w2QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + k))) →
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

theorem insertWotsPrefix_some_cases (wid : W2WotsId) (msgRoot : Bytes 16) :
    ∀ (ctr : Nat) (ys : List (BitVec 256)) (σ : QueryCache HashSpec) {q : Query} {y : BitVec 256},
      insertWotsPrefix wid msgRoot ctr ys σ q = some y →
      (∃ k, ys[k]? = some y ∧ q = w2QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + k))) ∨ σ q = some y
  | _, [], σ, _, _, h => Or.inr h
  | ctr, a :: ys, σ, q, y, h => by
      simp only [insertWotsPrefix] at h
      rcases insertWotsPrefix_some_cases wid msgRoot (ctr + 1) ys _ h with
        ⟨k, hk, hq⟩ | hbase
      · exact Or.inl ⟨k + 1, by simpa using hk, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hq⟩
      · by_cases heq : q = w2QDigestC wid msgRoot (BitVec.ofNat 24 ctr)
        · subst heq
          rw [QueryCache.cacheQuery_self, Option.some.injEq] at hbase
          exact Or.inl ⟨0, by simp [hbase]⟩
        · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hbase
          exact Or.inr hbase

/-- Insert WOTS+C grinding prefixes for a list of WOTS instances into cache `σ`. -/
def insertWotsTable (g : Table W2Source) (wp : W2WotsId → List (BitVec 256)) :
    List W2WotsId → QueryCache HashSpec → QueryCache HashSpec
  | [], σ => σ
  | w :: ws, σ =>
      insertWotsTable g wp ws (insertWotsPrefix w (g (w2ChildRoot w)) 0 (wp w) σ)

theorem insertWotsTable_apply_of_not_mem (g : Table W2Source) (wp : W2WotsId → List (BitVec 256)) :
    ∀ (ws : List W2WotsId) (σ : QueryCache HashSpec) {q : Query},
      (∀ w ∈ ws, ∀ m c, q ≠ w2QDigestC w m c) →
      insertWotsTable g wp ws σ q = σ q
  | [], σ, _, _ => rfl
  | w :: ws, σ, q, hne => by
      simp only [insertWotsTable]
      rw [insertWotsTable_apply_of_not_mem g wp ws _ (fun w' hw' => hne w' (List.mem_cons_of_mem w hw'))]
      exact insertWotsPrefix_apply_of_ne w (g (w2ChildRoot w)) 0 (wp w) σ
        (fun k _ => hne w (List.mem_cons_self ..) _ _)

theorem insertWotsTable_apply_of_mem (g : Table W2Source) (wp : W2WotsId → List (BitVec 256)) :
    ∀ (ws : List W2WotsId) (σ : QueryCache HashSpec), ws.Nodup →
      ∀ {wid : W2WotsId}, wid ∈ ws → (wp wid).length ≤ T_WOTS →
        ∀ {k : Nat} {y : BitVec 256}, (wp wid)[k]? = some y →
          insertWotsTable g wp ws σ (w2QDigestC wid (g (w2ChildRoot wid)) (BitVec.ofNat 24 k)) =
            some y
  | [], _, _, _, hmem, _, _, _, _ => by simp at hmem
  | w :: ws, σ, hnd, wid, hmem, hlen, k, y, hk => by
      rw [List.nodup_cons] at hnd
      simp only [insertWotsTable]
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · rw [insertWotsTable_apply_of_not_mem g wp ws _ (fun w' hw' m c heq =>
            hnd.1 (by have h := (w2QDigestC_inj.mp heq).1; subst h; exact hw'))]
        have h0 := insertWotsPrefix_apply_of_getElem? wid (g (w2ChildRoot wid)) 0 (wp wid) σ
          (by rw [Nat.zero_add]; exact hlen) hk
        exact cache_eq_of_arg _ (fun n => w2QDigestC wid (g (w2ChildRoot wid)) (BitVec.ofNat 24 n))
          (Nat.zero_add k).symm h0
      · exact insertWotsTable_apply_of_mem g wp ws _ hnd.2 htail hlen hk

theorem insertWotsTable_some_cases (g : Table W2Source) (wp : W2WotsId → List (BitVec 256)) :
    ∀ (ws : List W2WotsId) (σ : QueryCache HashSpec) {q : Query} {y : BitVec 256},
      insertWotsTable g wp ws σ q = some y →
      (∃ wid ∈ ws, ∃ k, (wp wid)[k]? = some y ∧
        q = w2QDigestC wid (g (w2ChildRoot wid)) (BitVec.ofNat 24 k)) ∨ σ q = some y
  | [], σ, _, _, h => Or.inr h
  | w :: ws, σ, q, y, h => by
      simp only [insertWotsTable] at h
      rcases insertWotsTable_some_cases g wp ws _ h with ⟨wid, hwid, k, hk, hq⟩ | hbase
      · exact Or.inl ⟨wid, List.mem_cons_of_mem w hwid, k, hk, hq⟩
      · rcases insertWotsPrefix_some_cases w (g (w2ChildRoot w)) 0 (wp w) σ hbase with
          ⟨k, hk, hq⟩ | hσ
        · exact Or.inl ⟨w, List.mem_cons_self .., k, hk, by simpa using hq⟩
        · exact Or.inr hσ

def mkSecretQ (sk : SecretKey) (sp : W2SecretPair) (_ : W2SecretPair → BitVec 256) : Query :=
  w2QSecret sk sp

def mkSiteQ (gSec : W2SecretPair × Bool → BitVec 128) (v : W2PublicSite)
    (fSite : W2PublicSite → BitVec 256) : Query :=
  w2QSite v ((w2Parents v).map fun u =>
    match u with
    | .inl sb => gSec sb
    | .inr w => trunc128 (fSite w))

theorem mkSiteQ_eq_w2QSite (g : Table W2Source) (hi : W2PublicSite → BitVec 128)
    (v : W2PublicSite) :
    mkSiteQ (fun sb => g (.inl sb)) v (fun w => BlindConfig.combine128 (g (.inr w)) (hi w)) =
      w2QSite v ((w2Parents v).map g) := by
  unfold mkSiteQ
  congr 1
  refine List.map_congr_left fun u _ => ?_
  cases u with
  | inl sb => rfl
  | inr w => exact trunc128_combine128 (g (.inr w)) (hi w)

/-- Pre-planted cache containing all secret PRF2 queries, all public circuit queries, and all
WOTS+C grinding prefix queries. -/
noncomputable def plantedSecretCache (sk : SecretKey) (g : Table W2Source) : QueryCache HashSpec :=
  cacheOfTable (mkSecretQ sk)
    (fun sp => BlindConfig.combine128 (g (.inl (sp, false))) (g (.inl (sp, true))))
    secretOrd ∅

noncomputable def plantedSiteCache (sk : SecretKey) (g : Table W2Source)
    (hi : W2PublicSite → BitVec 128) : QueryCache HashSpec :=
  cacheOfTable (mkSiteQ (fun sb => g (.inl sb)))
    (fun v => BlindConfig.combine128 (g (.inr v)) (hi v))
    siteOrd (plantedSecretCache sk g)

noncomputable def plantedCache (sk : SecretKey) (g : Table W2Source)
    (hi : W2PublicSite → BitVec 128) (wp : W2WotsId → List (BitVec 256)) : QueryCache HashSpec :=
  insertWotsTable g wp wotsIdList (plantedSiteCache sk g hi)

theorem w2QSecret_ne_w2QSite (sk : SecretKey) (sp : W2SecretPair) (v : W2PublicSite)
    (xs : List (Bytes 16)) : w2QSecret sk sp ≠ w2QSite v xs := by
  intro h
  have hd := congrArg w2DomainOf h
  simp at hd

theorem w2QSecret_ne_w2QDigestC (sk : SecretKey) (sp : W2SecretPair) (wid : W2WotsId)
    (m : Bytes 16) (c : Bytes 3) : w2QSecret sk sp ≠ w2QDigestC wid m c := by
  intro h
  have hd := congrArg w2DomainOf h
  simp at hd

theorem w2QSite_ne_w2QDigestC (v : W2PublicSite) (xs : List (Bytes 16)) (wid : W2WotsId)
    (m : Bytes 16) (c : Bytes 3) : w2QSite v xs ≠ w2QDigestC wid m c := by
  intro h
  have hd := congrArg w2DomainOf h
  simp at hd

theorem plantedCache_secret (sk : SecretKey) (g : Table W2Source)
    (hi : W2PublicSite → BitVec 128) (wp : W2WotsId → List (BitVec 256)) (sp : W2SecretPair) :
    plantedCache sk g hi wp (w2QSecret sk sp) =
      some (BlindConfig.combine128 (g (.inl (sp, false))) (g (.inl (sp, true)))) := by
  unfold plantedCache plantedSiteCache plantedSecretCache
  rw [insertWotsTable_apply_of_not_mem g wp wotsIdList _ (fun w _ m c => w2QSecret_ne_w2QDigestC sk sp w m c)]
  rw [cacheOfTable_apply_of_not_mem _ _ siteOrd _ (fun v _ => by
    rw [mkSiteQ_eq_w2QSite]; exact w2QSecret_ne_w2QSite sk sp v _)]
  exact cacheOfTable_apply_of_mem (mkSecretQ sk) _
    (fun s₁ s₂ hne heq => hne (w2QSecret_inj.mp heq).2) secretOrd ∅ secretOrd_nodup (mem_secretOrd sp)

theorem plantedCache_site (sk : SecretKey) (g : Table W2Source)
    (hi : W2PublicSite → BitVec 128) (wp : W2WotsId → List (BitVec 256)) (v : W2PublicSite) :
    plantedCache sk g hi wp (w2QSite v ((w2Parents v).map g)) =
      some (BlindConfig.combine128 (g (.inr v)) (hi v)) := by
  unfold plantedCache plantedSiteCache
  rw [insertWotsTable_apply_of_not_mem g wp wotsIdList _ (fun w _ m c => w2QSite_ne_w2QDigestC v _ w m c)]
  rw [← mkSiteQ_eq_w2QSite g hi v]
  exact cacheOfTable_apply_of_mem (mkSiteQ (fun sb => g (.inl sb))) _
    (fun v₁ v₂ hne heq => hne (w2QSite_site_eq heq)) siteOrd _ siteOrd_nodup (mem_siteOrd v)

theorem plantedCache_digestC (sk : SecretKey) (g : Table W2Source)
    (hi : W2PublicSite → BitVec 128) (wp : W2WotsId → List (BitVec 256))
    (wid : W2WotsId) (hlen : (wp wid).length ≤ T_WOTS) {k : Nat} {y : BitVec 256}
    (hk : (wp wid)[k]? = some y) :
    plantedCache sk g hi wp (w2QDigestC wid (g (w2ChildRoot wid)) (BitVec.ofNat 24 k)) = some y :=
  insertWotsTable_apply_of_mem g wp wotsIdList (plantedSiteCache sk g hi) wotsIdList_nodup
    (mem_wotsIdList wid) hlen hk

/-- Exact characterization of every entry in `plantedCache`. -/
theorem plantedCache_some_cases {sk : SecretKey} {g : Table W2Source}
    {hi : W2PublicSite → BitVec 128} {wp : W2WotsId → List (BitVec 256)}
    {q : Query} {y : BitVec 256}
    (h : plantedCache sk g hi wp q = some y) :
    (∃ sp : W2SecretPair,
      q = w2QSecret sk sp ∧
      y = BlindConfig.combine128 (g (.inl (sp, false))) (g (.inl (sp, true)))) ∨
    (∃ v : W2PublicSite,
      q = w2QSite v ((w2Parents v).map g) ∧
      y = BlindConfig.combine128 (g (.inr v)) (hi v)) ∨
    (∃ wid : W2WotsId, ∃ k : Nat,
      (wp wid)[k]? = some y ∧
      q = w2QDigestC wid (g (w2ChildRoot wid)) (BitVec.ofNat 24 k)) := by
  unfold plantedCache plantedSiteCache plantedSecretCache at h
  rcases insertWotsTable_some_cases g wp wotsIdList _ h with ⟨wid, _, k, hk, hq⟩ | hsite
  · exact Or.inr (Or.inr ⟨wid, k, hk, hq⟩)
  · rcases cacheOfTable_some_cases _ _ siteOrd _ hsite with ⟨v, _, hq, hy⟩ | hsec
    · rw [mkSiteQ_eq_w2QSite] at hq
      exact Or.inr (Or.inl ⟨v, hq, hy⟩)
    · rcases cacheOfTable_some_cases _ _ secretOrd ∅ hsec with ⟨sp, _, hq, hy⟩ | hempty
      · exact Or.inl ⟨sp, hq, hy⟩
      · simp at hempty

/-! #### Exact Pre-Planting Equivalence (`evalSPMF_planted_eq_empty`) -/

private theorem preplant_wotsPrefix_eq {α : Type} (p : OracleComp World α)
    (wid : W2WotsId) (msgRoot : Bytes 16) :
    ∀ (rem ctr : Nat) (σ : QueryCache HashSpec),
      (∀ k < rem, σ (w2QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + k))) = none) →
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
              (σ.cacheQuery (w2QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) y)] := by
        intro y
        split_ifs with hg
        · simp [insertWotsPrefix]
        · rw [bind_map_left]
          have hfresh' : ∀ k < rem,
              (σ.cacheQuery (w2QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) y)
                (w2QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + 1 + k))) = none := by
            intro k hk
            have hne : w2QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + 1 + k)) ≠
                w2QDigestC wid msgRoot (BitVec.ofNat 24 ctr) := by
              intro heq
              have hctr := (w2QDigestC_inj.mp heq).2.2
              have h1 : ctr + 1 + k < 2 ^ 24 := by unfold T_WOTS at hbd; omega
              have h2 : ctr < 2 ^ 24 := by unfold T_WOTS at hbd; omega
              have h3 := congrArg BitVec.toNat hctr
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h3
              omega
            rw [QueryCache.cacheQuery_of_ne σ y hne, show ctr + 1 + k = ctr + (k + 1) by omega]
            exact hfresh (k + 1) (by omega)
          simpa only [Function.comp_def, insertWotsPrefix] using
            preplant_wotsPrefix_eq p wid msgRoot rem (ctr + 1)
              (σ.cacheQuery (w2QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) y)
              hfresh' (by omega)
      calc
        𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
            (if wotsDigestGood y then pure [y] else (y :: ·) <$> sampleWotsPrefixAux rem) >>=
              fun ys => Prod.fst <$> (simulateQ worldOracle p).run
                (insertWotsPrefix wid msgRoot ctr ys σ)]
            = 𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
                Prod.fst <$> (simulateQ worldOracle p).run
                  (σ.cacheQuery (w2QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) y)] :=
              evalSPMF_bind_congr _ _ _ hbranch
        _ = 𝒮[Prod.fst <$> (simulateQ worldOracle p).run σ] :=
            preplant_one_query p σ (w2QDigestC wid msgRoot (BitVec.ofNat 24 ctr))
              (by simpa using hfresh 0 (by omega))

private theorem insertWotsTable_congr (g : Table W2Source)
    {wp₁ wp₂ : W2WotsId → List (BitVec 256)} :
    ∀ (ws : List W2WotsId) (σ : QueryCache HashSpec),
      (∀ w ∈ ws, wp₁ w = wp₂ w) →
      insertWotsTable g wp₁ ws σ = insertWotsTable g wp₂ ws σ
  | [], _, _ => rfl
  | w :: ws, σ, h => by
      simp only [insertWotsTable, h w (List.mem_cons_self ..)]
      exact insertWotsTable_congr g ws _ (fun w' hw' => h w' (List.mem_cons_of_mem w hw'))

private theorem preplant_wotsTable_eq {α : Type} (p : OracleComp World α) (g : Table W2Source) :
    ∀ (ws : List W2WotsId) (σ : QueryCache HashSpec), ws.Nodup →
      (∀ w ∈ ws, ∀ m c, σ (w2QDigestC w m c) = none) →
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
              (insertWotsPrefix w (g (w2ChildRoot w)) 0 ys σ)] := by
        intro ys
        have heq_tbl : ∀ rest : W2WotsId → List (BitVec 256),
            insertWotsTable g (Function.update rest w ys) (w :: ws) σ =
              insertWotsTable g rest ws (insertWotsPrefix w (g (w2ChildRoot w)) 0 ys σ) := by
          intro rest
          simp only [insertWotsTable, Function.update_self]
          exact insertWotsTable_congr g ws _ fun w' hw' =>
            Function.update_of_ne (fun h => hnd.1 (by subst h; exact hw')) _ _
        simp_rw [heq_tbl]
        refine preplant_wotsTable_eq p g ws _ hnd.2 fun w' hw' m c => ?_
        rw [insertWotsPrefix_apply_of_ne w (g (w2ChildRoot w)) 0 ys σ
          (fun k _ heq => hnd.1 ((w2QDigestC_inj.mp heq).1 ▸ hw'))]
        exact hfresh w' (List.mem_cons_of_mem w hw') m c
      calc
        𝒮[sampleWotsPrefix >>= fun ys =>
            sampleWotsTableAux ws >>= fun rest =>
              Prod.fst <$> (simulateQ worldOracle p).run
                (insertWotsTable g (Function.update rest w ys) (w :: ws) σ)]
            = 𝒮[sampleWotsPrefix >>= fun ys =>
                Prod.fst <$> (simulateQ worldOracle p).run
                  (insertWotsPrefix w (g (w2ChildRoot w)) 0 ys σ)] :=
              evalSPMF_bind_congr _ _ _ hinner
        _ = 𝒮[Prod.fst <$> (simulateQ worldOracle p).run σ] :=
            preplant_wotsPrefix_eq p w (g (w2ChildRoot w)) T_WOTS 0 σ
              (fun k _ => hfresh w (List.mem_cons_self ..) _ _) (by omega)

/-- Equivalence splitting `Table W2Source` into secret-pair `(lo, hi)` tables and site table. -/
def splitW2TableEquiv :
    Table W2Source ≃ ((W2SecretPair → BitVec 128) × (W2SecretPair → BitVec 128)) × (W2PublicSite → BitVec 128) where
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
        let rest ← w2RestLaw
        let g ← ($ᵗ Table W2Source : ProbComp (Table W2Source))
        Prod.fst <$> (simulateQ worldOracle p).run (plantedCache sk g rest.1 rest.2)] =
    𝒮[Prod.fst <$> (simulateQ worldOracle p).run ∅] := by
  -- Step 1: peel off `wp ← sampleWotsTable` using `preplant_wotsTable_eq`.
  have h1 :
      𝒮[do
          let rest ← w2RestLaw
          let g ← ($ᵗ Table W2Source : ProbComp (Table W2Source))
          Prod.fst <$> (simulateQ worldOracle p).run (plantedCache sk g rest.1 rest.2)] =
      𝒮[do
          let hi ← ($ᵗ (W2PublicSite → BitVec 128) : ProbComp (W2PublicSite → BitVec 128))
          let g ← ($ᵗ Table W2Source : ProbComp (Table W2Source))
          Prod.fst <$> (simulateQ worldOracle p).run (plantedSiteCache sk g hi)] := by
    unfold w2RestLaw plantedCache
    simp only [bind_assoc, pure_bind]
    refine evalSPMF_bind_congr _ _ _ fun hi => ?_
    rw [evalSPMF_bind_bind_swap]
    refine evalSPMF_bind_congr _ _ _ fun g => ?_
    refine preplant_wotsTable_eq p g wotsIdList (plantedSiteCache sk g hi) wotsIdList_nodup ?_
    intro w _ m c
    unfold plantedSiteCache plantedSecretCache
    rw [cacheOfTable_apply_of_not_mem _ _ siteOrd _ (fun v _ => by
      rw [mkSiteQ_eq_w2QSite]; exact (w2QSite_ne_w2QDigestC v _ w m c).symm)]
    rw [cacheOfTable_apply_of_not_mem _ _ secretOrd ∅ (fun sp _ =>
      (w2QSecret_ne_w2QDigestC sk sp w m c).symm)]
    rfl
  rw [h1]
  -- Step 2: split `g : Table W2Source` into `(gSecLo, gSecHi)` and `gSite`.
  have hsplitG :
      𝒮[splitW2TableEquiv.symm <$>
          ($ᵗ (((W2SecretPair → BitVec 128) × (W2SecretPair → BitVec 128)) ×
            (W2PublicSite → BitVec 128)) : ProbComp _)] =
      𝒮[($ᵗ Table W2Source : ProbComp (Table W2Source))] :=
    evalSPMF_map_bijective_uniform_cross
      (α := ((W2SecretPair → BitVec 128) × (W2SecretPair → BitVec 128)) × (W2PublicSite → BitVec 128))
      splitW2TableEquiv.symm splitW2TableEquiv.symm.bijective
  have hprod3 :
      𝒮[do
          let sec ← ($ᵗ ((W2SecretPair → BitVec 128) × (W2SecretPair → BitVec 128)) : ProbComp _)
          let gSite ← ($ᵗ (W2PublicSite → BitVec 128) : ProbComp _)
          pure (sec, gSite)] =
      𝒮[($ᵗ (((W2SecretPair → BitVec 128) × (W2SecretPair → BitVec 128)) ×
          (W2PublicSite → BitVec 128)) : ProbComp _)] :=
    evalSPMF_prod_uniform
  have hprodSite :
      𝒮[do
          let gSite ← ($ᵗ (W2PublicSite → BitVec 128) : ProbComp _)
          let hi ← ($ᵗ (W2PublicSite → BitVec 128) : ProbComp _)
          pure (gSite, hi)] =
      𝒮[($ᵗ ((W2PublicSite → BitVec 128) × (W2PublicSite → BitVec 128)) : ProbComp _)] :=
    evalSPMF_prod_uniform
  -- Re-express Step 1's RHS via `(sec, (gSite, hi))`.
  have h2 :
      𝒮[do
          let hi ← ($ᵗ (W2PublicSite → BitVec 128) : ProbComp _)
          let g ← ($ᵗ Table W2Source : ProbComp (Table W2Source))
          Prod.fst <$> (simulateQ worldOracle p).run (plantedSiteCache sk g hi)] =
      𝒮[do
          let sec ← ($ᵗ ((W2SecretPair → BitVec 128) × (W2SecretPair → BitVec 128)) : ProbComp _)
          let fSite ← ($ᵗ (W2PublicSite → BitVec 256) : ProbComp _)
          Prod.fst <$> (simulateQ worldOracle p).run
            (cacheOfTable (mkSiteQ (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1)) fSite siteOrd
              (cacheOfTable (mkSecretQ sk) ((splitTableEquiv W2SecretPair).symm sec) secretOrd ∅))] := by
    rw [evalSPMF_bind_bind_swap]
    rw [evalSPMF_bind, ← hsplitG, ← evalSPMF_bind, bind_map_left]
    rw [evalSPMF_bind, ← hprod3, ← evalSPMF_bind]
    simp only [bind_assoc, pure_bind]
    refine evalSPMF_bind_congr _ _ _ fun sec => ?_
    have hre :
        𝒮[do
            let gSite ← ($ᵗ (W2PublicSite → BitVec 128) : ProbComp _)
            let hi ← ($ᵗ (W2PublicSite → BitVec 128) : ProbComp _)
            Prod.fst <$> (simulateQ worldOracle p).run
              (plantedSiteCache sk (splitW2TableEquiv.symm (sec, gSite)) hi)] =
        𝒮[($ᵗ ((W2PublicSite → BitVec 128) × (W2PublicSite → BitVec 128)) : ProbComp _) >>= fun sh =>
            Prod.fst <$> (simulateQ worldOracle p).run
              (cacheOfTable (mkSiteQ (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1))
                ((splitTableEquiv W2PublicSite).symm sh) siteOrd
                (cacheOfTable (mkSecretQ sk) ((splitTableEquiv W2SecretPair).symm sec) secretOrd ∅))] := by
      -- Step 2b: combine `gSite` and `hi` into `(gSite, hi)`
      have harg : ∀ (gSite hi : W2PublicSite → BitVec 128),
          plantedSiteCache sk (splitW2TableEquiv.symm (sec, gSite)) hi =
            cacheOfTable (mkSiteQ (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1))
              ((splitTableEquiv W2PublicSite).symm (gSite, hi)) siteOrd
              (cacheOfTable (mkSecretQ sk) ((splitTableEquiv W2SecretPair).symm sec) secretOrd ∅) := by
        intro gSite hi
        unfold plantedSiteCache plantedSecretCache
        have hsec_fn : (fun sp => BlindConfig.combine128
            (splitW2TableEquiv.symm (sec, gSite) (.inl (sp, false)))
            (splitW2TableEquiv.symm (sec, gSite) (.inl (sp, true)))) =
            (splitTableEquiv W2SecretPair).symm sec := by
          funext sp; rfl
        have hsite_fn : (fun v => BlindConfig.combine128
            (splitW2TableEquiv.symm (sec, gSite) (.inr v)) (hi v)) =
            (splitTableEquiv W2PublicSite).symm (gSite, hi) := by
          funext v; rfl
        have hsec_mk : (fun sb => splitW2TableEquiv.symm (sec, gSite) (.inl sb)) =
            (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1) := by
          funext ⟨sp, b⟩; cases b <;> rfl
        rw [hsec_fn, hsite_fn, hsec_mk]
      have hrewrite :
          𝒮[do
              let gSite ← ($ᵗ (W2PublicSite → BitVec 128) : ProbComp _)
              let hi ← ($ᵗ (W2PublicSite → BitVec 128) : ProbComp _)
              Prod.fst <$> (simulateQ worldOracle p).run
                (plantedSiteCache sk (splitW2TableEquiv.symm (sec, gSite)) hi)] =
          𝒮[(do
              let gSite ← ($ᵗ (W2PublicSite → BitVec 128) : ProbComp _)
              let hi ← ($ᵗ (W2PublicSite → BitVec 128) : ProbComp _)
              pure (gSite, hi)) >>= fun sh =>
              Prod.fst <$> (simulateQ worldOracle p).run
                (cacheOfTable (mkSiteQ (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1))
                  ((splitTableEquiv W2PublicSite).symm sh) siteOrd
                  (cacheOfTable (mkSecretQ sk) ((splitTableEquiv W2SecretPair).symm sec) secretOrd ∅))] := by
        simp only [bind_assoc, pure_bind]
        exact evalSPMF_bind_congr _ _ _ fun gSite => evalSPMF_bind_congr _ _ _ fun hi => by rw [harg]
      rw [hrewrite, evalSPMF_bind, hprodSite, ← evalSPMF_bind]
    rw [hre]
    exact (uniform_splitTable (D := W2PublicSite)
      (k := fun fSite => Prod.fst <$> (simulateQ worldOracle p).run
        (cacheOfTable (mkSiteQ (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1)) fSite siteOrd
          (cacheOfTable (mkSecretQ sk) ((splitTableEquiv W2SecretPair).symm sec) secretOrd ∅)))).symm
  rw [h2]
  -- Step 3: peel off `fSite` via `Circuit.preplant_table_eq` along `siteOrd`.
  have h3 :
      𝒮[do
          let sec ← ($ᵗ ((W2SecretPair → BitVec 128) × (W2SecretPair → BitVec 128)) : ProbComp _)
          let fSite ← ($ᵗ (W2PublicSite → BitVec 256) : ProbComp _)
          Prod.fst <$> (simulateQ worldOracle p).run
            (cacheOfTable (mkSiteQ (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1)) fSite siteOrd
              (cacheOfTable (mkSecretQ sk) ((splitTableEquiv W2SecretPair).symm sec) secretOrd ∅))] =
      𝒮[do
          let sec ← ($ᵗ ((W2SecretPair → BitVec 128) × (W2SecretPair → BitVec 128)) : ProbComp _)
          Prod.fst <$> (simulateQ worldOracle p).run
            (cacheOfTable (mkSecretQ sk) ((splitTableEquiv W2SecretPair).symm sec) secretOrd ∅)] := by
    refine evalSPMF_bind_congr _ _ _ fun sec => ?_
    refine preplant_table_eq p (mkSiteQ (fun sb => if sb.2 then sec.2 sb.1 else sec.1 sb.1))
      (fun v₁ v₂ _ _ hne heq => hne (w2QSite_site_eq heq))
      siteOrd siteOrd_nodup mem_siteOrd _ ?_ ?_
    · intro v _ fSite
      exact cacheOfTable_apply_of_not_mem (mkSecretQ sk) _ secretOrd ∅
        (fun sp _ => (w2QSecret_ne_w2QSite sk sp v _).symm)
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
  rw [← uniform_splitTable (D := W2SecretPair)
    (k := fun fSec => Prod.fst <$> (simulateQ worldOracle p).run (cacheOfTable (mkSecretQ sk) fSec secretOrd ∅))]
  exact preplant_table_eq p (mkSecretQ sk)
    (fun s₁ s₂ _ _ hne heq => hne (w2QSecret_inj.mp heq).2)
    secretOrd secretOrd_nodup mem_secretOrd ∅
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => rfl)

/-! ### 3. Tape-Backed Real World Oracle & Exact Pre-Sampling Equivalence -/

/-- Real-world oracle on `W2Marked` that consumes pre-sampled `(pos, idxs)` rows from `tapeRem`
on uncached accepting `.honestSignPow` queries and delegates everything else to `worldOracle`. -/
def tapeWorldStep (sk : SecretKey) :
    QueryImpl W2Marked (StateT (QueryCache HashSpec × DigestTape) ProbComp)
  | .honestSignPow m r ctr => fun (c, rem) =>
      let q := qHmsg ctr m r
      match c q with
      | some y => pure (y, (c, rem))
      | none => do
          let powBits ← ($ᵗ BitVec 24 : ProbComp (BitVec 24))
          let restBits ← ($ᵗ BitVec 76 : ProbComp (BitVec 76))
          if powOk powBits then
            match rem with
            | row :: rem' =>
                let y := w2SplitHmsg.symm (powBits, row.1, row.2, restBits)
                pure (y, (c.cacheQuery q y, rem'))
            | [] => do
                let row ← ($ᵗ DigestRow : ProbComp DigestRow)
                let y := w2SplitHmsg.symm (powBits, row.1, row.2, restBits)
                pure (y, (c.cacheQuery q y, []))
          else do
            let row ← ($ᵗ DigestRow : ProbComp DigestRow)
            let y := w2SplitHmsg.symm (powBits, row.1, row.2, restBits)
            pure (y, (c.cacheQuery q y, rem))
  | .coin n => fun (c, rem) => do
      let (a, c') ← (simulateQ worldOracle (w2Expand sk (.coin n))).run c
      pure (a, (c', rem))
  | .honestKeygen => fun (c, rem) => do
      let (a, c') ← (simulateQ worldOracle (w2Expand sk .honestKeygen)).run c
      pure (a, (c', rem))
  | .honestSignR m => fun (c, rem) => do
      let (a, c') ← (simulateQ worldOracle (w2Expand sk (.honestSignR m))).run c
      pure (a, (c', rem))
  | .honestSignBody pos idxs r powCtr => fun (c, rem) => do
      let (a, c') ← (simulateQ worldOracle (w2Expand sk (.honestSignBody pos idxs r powCtr))).run c
      pure (a, (c', rem))
  | .pub raw => fun (c, rem) => do
      let (a, c') ← (simulateQ worldOracle (w2Expand sk (.pub raw))).run c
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

theorem evalSPMF_tapeWorld_eq_world {α : Type} (sk : SecretKey) (p : OracleComp W2Marked α) :
    ∀ (N : Nat) (c : QueryCache HashSpec),
      𝒮[sampleDigestTape N >>= fun tape =>
          Prod.fst <$> (simulateQ (tapeWorldStep sk) p).run (c, tape)] =
      𝒮[Prod.fst <$> (simulateQ worldOracle (simulateQ (w2Expand sk) p)).run c] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      intro N c
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      exact evalSPMF_bind_ignore (sampleDigestTape N) (pure a)
  | query_bind q k ih =>
      intro N c
      have hL : ∀ tape,
          Prod.fst <$> (simulateQ (tapeWorldStep sk) (liftM (OracleSpec.query q) >>= k)).run (c, tape) =
            (tapeWorldStep sk q).run (c, tape) >>= fun res =>
              Prod.fst <$> (simulateQ (tapeWorldStep sk) (k res.1)).run res.2 := by
        intro tape
        rw [simulateQ_query_bind, StateT.run_bind, map_bind]; rfl
      have hR :
          Prod.fst <$> (simulateQ worldOracle (simulateQ (w2Expand sk) (liftM (OracleSpec.query q) >>= k))).run c =
            (simulateQ worldOracle (w2Expand sk q)).run c >>= fun res =>
              Prod.fst <$> (simulateQ worldOracle (simulateQ (w2Expand sk) (k res.1))).run res.2 := by
        have hq : simulateQ (w2Expand sk) (liftM (OracleSpec.query q) >>= k) =
            w2Expand sk q >>= fun y => simulateQ (w2Expand sk) (k y) := by
          rw [simulateQ_query_bind]; rfl
        rw [hq, simulateQ_bind, StateT.run_bind, map_bind]
      simp_rw [hL, hR]
      cases q with
      | coin n =>
          have hstep : ∀ tape,
              (tapeWorldStep sk (.coin n)).run (c, tape) =
                (simulateQ worldOracle (w2Expand sk (.coin n))).run c >>= fun res => pure (res.1, (res.2, tape)) :=
            fun _ => rfl
          simp_rw [hstep, bind_assoc, pure_bind]
          rw [evalSPMF_bind_bind_swap]
          exact evalSPMF_bind_congr _ _ _ fun res => ih res.1 N res.2
      | honestKeygen =>
          have hstep : ∀ tape,
              (tapeWorldStep sk .honestKeygen).run (c, tape) =
                (simulateQ worldOracle (w2Expand sk .honestKeygen)).run c >>= fun res => pure (res.1, (res.2, tape)) :=
            fun _ => rfl
          simp_rw [hstep, bind_assoc, pure_bind]
          rw [evalSPMF_bind_bind_swap]
          exact evalSPMF_bind_congr _ _ _ fun res => ih res.1 N res.2
      | honestSignR m =>
          have hstep : ∀ tape,
              (tapeWorldStep sk (.honestSignR m)).run (c, tape) =
                (simulateQ worldOracle (w2Expand sk (.honestSignR m))).run c >>= fun res => pure (res.1, (res.2, tape)) :=
            fun _ => rfl
          simp_rw [hstep, bind_assoc, pure_bind]
          rw [evalSPMF_bind_bind_swap]
          exact evalSPMF_bind_congr _ _ _ fun res => ih res.1 N res.2
      | honestSignBody pos idxs r powCtr =>
          have hstep : ∀ tape,
              (tapeWorldStep sk (.honestSignBody pos idxs r powCtr)).run (c, tape) =
                (simulateQ worldOracle (w2Expand sk (.honestSignBody pos idxs r powCtr))).run c >>=
                  fun res => pure (res.1, (res.2, tape)) :=
            fun _ => rfl
          simp_rw [hstep, bind_assoc, pure_bind]
          rw [evalSPMF_bind_bind_swap]
          exact evalSPMF_bind_congr _ _ _ fun res => ih res.1 N res.2
      | pub raw =>
          have hstep : ∀ tape,
              (tapeWorldStep sk (.pub raw)).run (c, tape) =
                (simulateQ worldOracle (w2Expand sk (.pub raw))).run c >>= fun res => pure (res.1, (res.2, tape)) :=
            fun _ => rfl
          simp_rw [hstep, bind_assoc, pure_bind]
          rw [evalSPMF_bind_bind_swap]
          exact evalSPMF_bind_congr _ _ _ fun res => ih res.1 N res.2
      | honestSignPow m r ctr =>
          let qh := qHmsg ctr m r
          rcases hc : c qh with _ | y
          · -- Uncached honest PoW query: swap `(powBits, restBits)` before `sampleDigestTape N`.
            have hw : (simulateQ worldOracle (w2Expand sk (.honestSignPow m r ctr))).run c =
                ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, c.cacheQuery qh y) :=
              evalSPMF_worldOracle_hmsg_none qh c hc
            rw [hw]
            simp only [bind_assoc, pure_bind]
            -- Factor `$ᵗ BitVec 256` on RHS via `splitHmsg_sample_eq`.
            have hrhs_split :
                𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
                    Prod.fst <$> (simulateQ worldOracle (simulateQ (w2Expand sk) (k y))).run
                      (c.cacheQuery qh y)] =
                𝒮[do
                    let powBits ← ($ᵗ BitVec 24 : ProbComp (BitVec 24))
                    let restBits ← ($ᵗ BitVec 76 : ProbComp (BitVec 76))
                    let row ← ($ᵗ DigestRow : ProbComp DigestRow)
                    let y := w2SplitHmsg.symm (powBits, row.1, row.2, restBits)
                    Prod.fst <$> (simulateQ worldOracle (simulateQ (w2Expand sk) (k y))).run
                      (c.cacheQuery qh y)] := by
              rw [evalSPMF_bind, ← splitHmsg_sample_eq w2SplitHmsg, ← evalSPMF_bind]
              simp only [bind_assoc, pure_bind]
              refine evalSPMF_bind_congr _ _ _ fun powBits => ?_
              rw [evalSPMF_bind_bind_swap]
            rw [hrhs_split]
            -- Now rewrite LHS by unfolding `tapeWorldStep` at `hc` and swapping `(powBits, restBits)`.
            have hlhs_step : ∀ tape,
                (tapeWorldStep sk (.honestSignPow m r ctr)).run (c, tape) >>= (fun res =>
                  Prod.fst <$> (simulateQ (tapeWorldStep sk) (k res.1)).run res.2) =
                (do
                  let powBits ← ($ᵗ BitVec 24 : ProbComp (BitVec 24))
                  let restBits ← ($ᵗ BitVec 76 : ProbComp (BitVec 76))
                  if powOk powBits then
                    match tape with
                    | row :: rem' =>
                        let y := w2SplitHmsg.symm (powBits, row.1, row.2, restBits)
                        Prod.fst <$> (simulateQ (tapeWorldStep sk) (k y)).run (c.cacheQuery qh y, rem')
                    | [] => do
                        let row ← ($ᵗ DigestRow : ProbComp DigestRow)
                        let y := w2SplitHmsg.symm (powBits, row.1, row.2, restBits)
                        Prod.fst <$> (simulateQ (tapeWorldStep sk) (k y)).run (c.cacheQuery qh y, [])
                  else do
                    let row ← ($ᵗ DigestRow : ProbComp DigestRow)
                    let y := w2SplitHmsg.symm (powBits, row.1, row.2, restBits)
                    Prod.fst <$> (simulateQ (tapeWorldStep sk) (k y)).run (c.cacheQuery qh y, tape)) := by
              intro tape
              dsimp only [tapeWorldStep, StateT.run]
              change (match c qh with | some y => _ | none => _) >>= _ = _
              rw [hc]
              simp only [bind_assoc]
              refine bind_congr fun powBits => bind_congr fun restBits => ?_
              split_ifs
              · cases tape with
                | nil => simp only [bind_assoc, pure_bind]; rfl
                | cons row rem' => simp only [pure_bind]; rfl
              · simp only [bind_assoc, pure_bind]; rfl
            simp_rw [hlhs_step]
            rw [evalSPMF_bind_bind_swap]
            refine evalSPMF_bind_congr _ _ _ fun powBits => ?_
            rw [evalSPMF_bind_bind_swap]
            refine evalSPMF_bind_congr _ _ _ fun restBits => ?_
            by_cases hpow : powOk powBits = true
            · simp_rw [if_pos hpow]
              cases N with
              | zero =>
                  simp only [sampleDigestTape, pure_bind]
                  refine evalSPMF_bind_congr _ _ _ fun row => ?_
                  let y := w2SplitHmsg.symm (powBits, row.1, row.2, restBits)
                  have ih0 := ih y 0 (c.cacheQuery qh y)
                  simpa [sampleDigestTape] using ih0
              | succ n =>
                  simp only [sampleDigestTape, bind_assoc, pure_bind]
                  refine evalSPMF_bind_congr _ _ _ fun row => ?_
                  exact ih (w2SplitHmsg.symm (powBits, row.1, row.2, restBits)) n (c.cacheQuery qh _)
            · simp_rw [if_neg hpow]
              rw [evalSPMF_bind_bind_swap]
              refine evalSPMF_bind_congr _ _ _ fun row => ?_
              exact ih (w2SplitHmsg.symm (powBits, row.1, row.2, restBits)) N (c.cacheQuery qh _)
          · -- Cached honest PoW query: both return `y` with unchanged cache and tape.
            have hw : (simulateQ worldOracle (w2Expand sk (.honestSignPow m r ctr))).run c =
                pure (y, c) := by
              dsimp only [w2Expand]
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
    (p : OracleComp W2Marked α) :
    𝒮[do
        let tape ← sampleDigestTape N_LIFE
        let rest ← w2RestLaw
        let g ← ($ᵗ Table W2Source : ProbComp (Table W2Source))
        Prod.fst <$> (simulateQ (tapeWorldStep sk) p).run
          (plantedCache sk g rest.1 rest.2, tape)] =
    𝒮[Prod.fst <$> (simulateQ worldOracle (simulateQ (w2Expand sk) p)).run ∅] := by
  calc
    𝒮[do
        let tape ← sampleDigestTape N_LIFE
        let rest ← w2RestLaw
        let g ← ($ᵗ Table W2Source : ProbComp (Table W2Source))
        Prod.fst <$> (simulateQ (tapeWorldStep sk) p).run
          (plantedCache sk g rest.1 rest.2, tape)]
        = 𝒮[do
            let rest ← w2RestLaw
            let g ← ($ᵗ Table W2Source : ProbComp (Table W2Source))
            let tape ← sampleDigestTape N_LIFE
            Prod.fst <$> (simulateQ (tapeWorldStep sk) p).run
              (plantedCache sk g rest.1 rest.2, tape)] := by
          rw [evalSPMF_bind_bind_swap]
          refine evalSPMF_bind_congr _ _ _ fun rest => ?_
          rw [evalSPMF_bind_bind_swap]
    _ = 𝒮[do
            let rest ← w2RestLaw
            let g ← ($ᵗ Table W2Source : ProbComp (Table W2Source))
            Prod.fst <$> (simulateQ worldOracle (simulateQ (w2Expand sk) p)).run
              (plantedCache sk g rest.1 rest.2)] := by
          refine evalSPMF_bind_congr _ _ _ fun rest => evalSPMF_bind_congr _ _ _ fun g => ?_
          exact evalSPMF_tapeWorld_eq_world sk p N_LIFE (plantedCache sk g rest.1 rest.2)
    _ = 𝒮[Prod.fst <$> (simulateQ worldOracle (simulateQ (w2Expand sk) p)).run ∅] :=
          evalSPMF_planted_eq_empty sk (simulateQ (w2Expand sk) p)

/-! ### 4. Deterministic Evaluation of `keygenCore` & `signBodyCore` on Planted Caches -/

/-- Cache `c` agrees with `plantedCache sk g hi wp` on all planted secret, circuit, and WOTS+C
grinding-prefix queries. -/
structure ExtendsPlanted (sk : SecretKey) (g : Table W2Source)
    (hi : W2PublicSite → BitVec 128) (wp : W2WotsId → List (BitVec 256))
    (c : QueryCache HashSpec) : Prop where
  secret : ∀ sp : W2SecretPair,
    c (w2QSecret sk sp) = some (BlindConfig.combine128 (g (.inl (sp, false))) (g (.inl (sp, true))))
  site : ∀ v : W2PublicSite,
    c (w2QSite v ((w2Parents v).map g)) = some (BlindConfig.combine128 (g (.inr v)) (hi v))
  digestC : ∀ (wid : W2WotsId) (k : Nat) (y : BitVec 256),
    (wp wid)[k]? = some y →
    c (w2QDigestC wid (g (w2ChildRoot wid)) (BitVec.ofNat 24 k)) = some y

theorem extendsPlanted_plantedCache (sk : SecretKey) (g : Table W2Source)
    (hi : W2PublicSite → BitVec 128) (wp : W2WotsId → List (BitVec 256))
    (hlen : ∀ w, (wp w).length ≤ T_WOTS) :
    ExtendsPlanted sk g hi wp (plantedCache sk g hi wp) where
  secret sp := plantedCache_secret sk g hi wp sp
  site v := plantedCache_site sk g hi wp v
  digestC wid _ _ hk := plantedCache_digestC sk g hi wp wid (hlen wid) hk

theorem ExtendsPlanted.cacheQuery {sk g hi wp c} (h : ExtendsPlanted sk g hi wp c)
    {q : Query} (hnone : c q = none) (y : BitVec 256) :
    ExtendsPlanted sk g hi wp (c.cacheQuery q y) where
  secret sp := by
    have hne : w2QSecret sk sp ≠ q := fun heq => by rw [← heq, h.secret sp] at hnone; simp at hnone
    rw [QueryCache.cacheQuery_of_ne c y hne]; exact h.secret sp
  site v := by
    have hne : w2QSite v ((w2Parents v).map g) ≠ q := fun heq => by rw [← heq, h.site v] at hnone; simp at hnone
    rw [QueryCache.cacheQuery_of_ne c y hne]; exact h.site v
  digestC wid k z hk := by
    have hne : w2QDigestC wid (g (w2ChildRoot wid)) (BitVec.ofNat 24 k) ≠ q := fun heq => by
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

/-! #### 4a. Planted Evaluation of FORS -/

private theorem eval_forsTree_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (pos : BitVec 44) (t : Fin 8) (targetLeaf : Nat) :
    ∀ (h : Nat) (hh : h ≤ 13) (startPair : Nat)
      (hdvd : 2 ^ h ∣ startPair) (hbound : startPair + 2 ^ h ≤ 2 ^ 13),
      ∃ (auth : Fin (h + 1) → Bytes 16) (skVal : Bytes 16),
        (simulateQ worldOracle (liftM (forsTree pos t sk targetLeaf h startPair) :
          OracleComp World _)).run c =
          pure ((g (.inr (.forsNode pos t ⟨h, by omega⟩
            ⟨startPair / 2 ^ h, by
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)]
              have hpow : 2 ^ (13 - h) * 2 ^ h = 2 ^ 13 := by rw [← pow_add]; congr 1; omega
              have hpos := Nat.two_pow_pos h
              rw [hpow]; omega⟩)), auth, skVal), c) ∧
        (2 * startPair ≤ targetLeaf → targetLeaf < 2 * (startPair + 2 ^ h) →
          skVal = g (forsSkSource pos t (BitVec.ofNat 14 targetLeaf)) ∧
          ∀ j : Fin (h + 1),
            auth j = g (forsAuthSource pos t (BitVec.ofNat 14 targetLeaf) ⟨j.val, by omega⟩))
  | 0, hh, startPair, _, hbound => by
      have hsp_lt : startPair < 2 ^ 13 := by simpa using hbound
      have hprf : (simulateQ worldOracle (liftM (hashPrf2Fors pos t startPair sk) :
          OracleComp World _)).run c =
          pure ((g (.inl (.fors pos t ⟨startPair, hsp_lt⟩, false)),
                 g (.inl (.fors pos t ⟨startPair, hsp_lt⟩, true))), c) := by
        unfold hashPrf2Fors
        refine run_world_map splitPrf2 ?_ (splitPrf2_combine128 _ _)
        have hq := hpl.secret (.fors pos t ⟨startPair, hsp_lt⟩)
        exact run_world_hashQuery hq
      have hl0 : (simulateQ worldOracle (liftM (hashForsLeaf pos t (2 * startPair)
          (g (.inl (.fors pos t ⟨startPair, hsp_lt⟩, false)))) : OracleComp World _)).run c =
          pure (g (.inr (.forsLeaf pos t ⟨2 * startPair, by omega⟩)), c) := by
        unfold hashForsLeaf
        have hq := hpl.site (.forsLeaf pos t ⟨2 * startPair, by omega⟩)
        have hpar : w2QSite (.forsLeaf pos t ⟨2 * startPair, by omega⟩)
            ((w2Parents (.forsLeaf pos t ⟨2 * startPair, by omega⟩)).map g) =
            qForsLeaf (pos48 pos) (addr16 t.val) (addr16 (2 * startPair))
              (g (.inl (.fors pos t ⟨startPair, hsp_lt⟩, false))) := by
          simp [w2QSite, w2Parents, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
        rw [hpar] at hq
        exact run_world_map trunc128 (run_world_hashQuery hq) (trunc128_combine128 _ _)
      have hl1 : (simulateQ worldOracle (liftM (hashForsLeaf pos t (2 * startPair + 1)
          (g (.inl (.fors pos t ⟨startPair, hsp_lt⟩, true)))) : OracleComp World _)).run c =
          pure (g (.inr (.forsLeaf pos t ⟨2 * startPair + 1, by omega⟩)), c) := by
        unfold hashForsLeaf
        have hq := hpl.site (.forsLeaf pos t ⟨2 * startPair + 1, by omega⟩)
        have hdiv : (2 * startPair + 1) / 2 = startPair := by omega
        have hmod : (2 * startPair + 1) % 2 = 1 := by omega
        have hpar : w2QSite (.forsLeaf pos t ⟨2 * startPair + 1, by omega⟩)
            ((w2Parents (.forsLeaf pos t ⟨2 * startPair + 1, by omega⟩)).map g) =
            qForsLeaf (pos48 pos) (addr16 t.val) (addr16 (2 * startPair + 1))
              (g (.inl (.fors pos t ⟨startPair, hsp_lt⟩, true))) := by
          simp [w2QSite, w2Parents, hdiv, hmod]
        rw [hpar] at hq
        exact run_world_map trunc128 (run_world_hashQuery hq) (trunc128_combine128 _ _)
      have hpar_node : (simulateQ worldOracle (liftM (hashForsNode pos t 1 startPair
          (g (.inr (.forsLeaf pos t ⟨2 * startPair, by omega⟩)))
          (g (.inr (.forsLeaf pos t ⟨2 * startPair + 1, by omega⟩)))) : OracleComp World _)).run c =
          pure (g (.inr (.forsNode pos t ⟨0, by omega⟩ ⟨startPair, by simpa using hsp_lt⟩)), c) := by
        unfold hashForsNode
        have hq := hpl.site (.forsNode pos t ⟨0, by omega⟩ ⟨startPair, by simpa using hsp_lt⟩)
        have hpar : w2QSite (.forsNode pos t ⟨0, by omega⟩ ⟨startPair, by simpa using hsp_lt⟩)
            ((w2Parents (.forsNode pos t ⟨0, by omega⟩ ⟨startPair, by simpa using hsp_lt⟩)).map g) =
            qForsNode (pos48 pos) (addr16 t.val) (addr16 1) (addr16 startPair)
              (g (.inr (.forsLeaf pos t ⟨2 * startPair, by omega⟩)))
              (g (.inr (.forsLeaf pos t ⟨2 * startPair + 1, by omega⟩))) := by
          simp [w2QSite, w2Parents]
        rw [hpar] at hq
        exact run_world_map trunc128 (run_world_hashQuery hq) (trunc128_combine128 _ _)
      let inLeft := targetLeaf == 2 * startPair
      let auth : Fin 1 → Bytes 16 := fun _ =>
        if inLeft then g (.inr (.forsLeaf pos t ⟨2 * startPair + 1, by omega⟩))
        else g (.inr (.forsLeaf pos t ⟨2 * startPair, by omega⟩))
      let skVal :=
        if inLeft then g (.inl (.fors pos t ⟨startPair, hsp_lt⟩, false))
        else g (.inl (.fors pos t ⟨startPair, hsp_lt⟩, true))
      refine ⟨auth, skVal, ?_, ?_⟩
      · unfold forsTree
        refine run_world_bind hprf (run_world_bind hl0 (run_world_bind hl1 (run_world_bind hpar_node ?_)))
        simp [auth, skVal, inLeft]
      · intro hge hlt
        have hlt14 : targetLeaf < 2 ^ 14 := by
          simp only [pow_zero] at hlt
          have h2 : 2 * 2 ^ 13 = 2 ^ 14 := by decide
          omega
        have htoNat : (BitVec.ofNat 14 targetLeaf).toNat = targetLeaf := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt14
        have hcases : targetLeaf = 2 * startPair ∨ targetLeaf = 2 * startPair + 1 := by
          simp only [pow_zero] at hlt; omega
        refine ⟨?_, ?_⟩
        · rcases hcases with heq | heq
          · subst heq
            simp [skVal, inLeft, forsSkSource, htoNat, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
          · subst heq
            have hne : (2 * startPair + 1 == 2 * startPair) = false := beq_false_of_ne (by omega)
            have hdiv : (2 * startPair + 1) / 2 = startPair := by omega
            have hmod : (2 * startPair + 1) % 2 = 1 := by omega
            simp [skVal, inLeft, hne, forsSkSource, htoNat, hdiv, hmod]
        · intro j
          have hj0 : j.val = 0 := by omega
          rcases hcases with heq | heq
          · subst heq
            simp [auth, inLeft, forsAuthSource, htoNat]
          · subst heq
            have hne : (2 * startPair + 1 == 2 * startPair) = false := beq_false_of_ne (by omega)
            have hmod : ((2 * startPair + 1) % 2 == 0) = false := beq_false_of_ne (by omega)
            simp only [auth, inLeft, hne, Bool.false_eq_true, ↓reduceIte, forsAuthSource, hj0,
              ↓reduceDIte, htoNat, hmod, Nat.add_sub_cancel]
  | h + 1, hh, startPair, hdvd, hbound => by
      have hdvdL : 2 ^ h ∣ startPair := dvd_trans (pow_dvd_pow 2 (Nat.le_succ h)) hdvd
      have hdvdR : 2 ^ h ∣ startPair + 2 ^ h := dvd_add hdvdL (dvd_refl _)
      have hpow_add : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ, Nat.mul_two]
      obtain ⟨lAuth, lSk, hL, hLprop⟩ := eval_forsTree_planted hpl pos t targetLeaf h (by omega)
        startPair hdvdL (by omega)
      obtain ⟨rAuth, rSk, hR, hRprop⟩ := eval_forsTree_planted hpl pos t targetLeaf h (by omega)
        (startPair + 2 ^ h) hdvdR (by omega)
      have hidx_lt : startPair / 2 ^ (h + 1) < 2 ^ (13 - (h + 1)) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (h + 1))]
        have hpow : 2 ^ (13 - (h + 1)) * 2 ^ (h + 1) = 2 ^ 13 := by rw [← pow_add]; congr 1; omega
        omega
      have hdivL : startPair / 2 ^ h = 2 * (startPair / 2 ^ (h + 1)) := by
        obtain ⟨q, rfl⟩ := hdvd
        rw [show 2 ^ (h + 1) * q = 2 ^ h * (2 * q) by rw [pow_succ]; ring]
        rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos h)]
        rw [show 2 ^ h * (2 * q) = 2 ^ (h + 1) * q by rw [pow_succ]; ring]
        rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos (h + 1))]
      have hdivR : (startPair + 2 ^ h) / 2 ^ h = 2 * (startPair / 2 ^ (h + 1)) + 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos h), hdivL]
      have hltL : startPair / 2 ^ h < 2 ^ (13 - h) := by
        rw [hdivL]
        conv_rhs => rw [show 13 - h = (13 - (h + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
        omega
      have hltR : (startPair + 2 ^ h) / 2 ^ h < 2 ^ (13 - h) := by
        rw [hdivR]
        conv_rhs => rw [show 13 - h = (13 - (h + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
        omega
      have hnode : (simulateQ worldOracle (liftM (hashForsNode pos t (h + 2)
          (startPair / 2 ^ (h + 1))
          (g (.inr (.forsNode pos t ⟨h, by omega⟩ ⟨startPair / 2 ^ h, hltL⟩)))
          (g (.inr (.forsNode pos t ⟨h, by omega⟩ ⟨(startPair + 2 ^ h) / 2 ^ h, hltR⟩)))) :
          OracleComp World _)).run c =
          pure (g (.inr (.forsNode pos t ⟨h + 1, by omega⟩ ⟨startPair / 2 ^ (h + 1), hidx_lt⟩)), c) := by
        unfold hashForsNode
        have hq := hpl.site (.forsNode pos t ⟨h + 1, by omega⟩ ⟨startPair / 2 ^ (h + 1), hidx_lt⟩)
        have hpar : w2QSite (.forsNode pos t ⟨h + 1, by omega⟩ ⟨startPair / 2 ^ (h + 1), hidx_lt⟩)
            ((w2Parents (.forsNode pos t ⟨h + 1, by omega⟩ ⟨startPair / 2 ^ (h + 1), hidx_lt⟩)).map g) =
            qForsNode (pos48 pos) (addr16 t.val) (addr16 (h + 2)) (addr16 (startPair / 2 ^ (h + 1)))
              (g (.inr (.forsNode pos t ⟨h, by omega⟩ ⟨startPair / 2 ^ h, hltL⟩)))
              (g (.inr (.forsNode pos t ⟨h, by omega⟩ ⟨(startPair + 2 ^ h) / 2 ^ h, hltR⟩))) := by
          dsimp only [w2QSite, w2Parents]
          simp only [Nat.succ_ne_zero, ↓reduceDIte, List.map_cons, List.map_nil, List.getD_cons_zero,
            List.getD_cons_succ]
          congr 2
          · exact congrArg Sum.inr (congrArg (W2PublicSite.forsNode pos t ⟨h, _⟩) (Fin.ext hdivL.symm))
          · exact congrArg Sum.inr (congrArg (W2PublicSite.forsNode pos t ⟨h, _⟩) (Fin.ext hdivR.symm))
        rw [hpar] at hq
        exact run_world_map trunc128 (run_world_hashQuery hq) (trunc128_combine128 _ _)
      let inLeft := targetLeaf < 2 * (startPair + 2 ^ h)
      let auth : Fin (h + 2) → Bytes 16 := fun j =>
        if hj : j.val < h + 1 then
          (if inLeft then lAuth else rAuth) ⟨j.val, hj⟩
        else
          if inLeft then g (.inr (.forsNode pos t ⟨h, by omega⟩ ⟨(startPair + 2 ^ h) / 2 ^ h, hltR⟩))
          else g (.inr (.forsNode pos t ⟨h, by omega⟩ ⟨startPair / 2 ^ h, hltL⟩))
      let skVal := if inLeft then lSk else rSk
      refine ⟨auth, skVal, ?_, ?_⟩
      · unfold forsTree
        refine run_world_bind hL (run_world_bind hR (run_world_bind hnode ?_))
        simp [auth, skVal, inLeft]
      · intro hge hlt
        have hlt14 : targetLeaf < 2 ^ 14 := by
          have h2 : 2 * 2 ^ 13 = 2 ^ 14 := by decide
          omega
        have htoNat : (BitVec.ofNat 14 targetLeaf).toNat = targetLeaf := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt14
        by_cases hil : targetLeaf < 2 * (startPair + 2 ^ h)
        · have ⟨hsk, hauth⟩ := hLprop hge hil
          refine ⟨by simp [skVal, inLeft, hil, hsk], fun j => ?_⟩
          by_cases hj : j.val < h + 1
          · simp only [auth, hj, ↓reduceDIte, inLeft, hil, ↓reduceIte]
            exact hauth ⟨j.val, hj⟩
          · have hj_eq : j.val = h + 1 := by omega
            simp only [auth, hj, ↓reduceDIte, inLeft, hil, ↓reduceIte]
            dsimp only [forsAuthSource]
            rw [dif_neg (by omega)]
            have hnode_eq : targetLeaf / 2 ^ (h + 1) = startPair / 2 ^ h := by
              obtain ⟨q, rfl⟩ := hdvd
              have hmul : 2 ^ (h + 1) * q = 2 ^ h * (2 * q) := by rw [pow_succ]; ring
              have hlo_eq : (2 * q) * 2 ^ (h + 1) = 2 * (2 ^ (h + 1) * q) := by ring
              have hhi_eq : (2 * q + 1) * 2 ^ (h + 1) = 2 * (2 ^ (h + 1) * q + 2 ^ h) := by rw [pow_succ]; ring
              have hlo : (2 * q) * 2 ^ (h + 1) ≤ targetLeaf := by rw [hlo_eq]; exact hge
              have hhi : targetLeaf < (2 * q + 1) * 2 ^ (h + 1) := by rw [hhi_eq]; exact hil
              have h1 : targetLeaf / 2 ^ (h + 1) = 2 * q := Nat.div_eq_of_lt_le hlo hhi
              have h2 : (2 ^ (h + 1) * q) / 2 ^ h = 2 * q := by
                rw [hmul]; exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos h)
              omega
            have heven : (targetLeaf / 2 ^ (h + 1)) % 2 = 0 := by rw [hnode_eq, hdivL]; omega
            congr 1; congr 1
            have : ∀ (a b : Fin 14) (ha : a = b)
                (x : Fin (2 ^ (13 - a.val))) (y : Fin (2 ^ (13 - b.val))),
                x.val = y.val → W2PublicSite.forsNode pos t a x = W2PublicSite.forsNode pos t b y := by
              rintro a _ rfl x y hxy; exact congrArg _ (Fin.ext hxy)
            apply this _ _ (Fin.ext (by simp [hj_eq]))
            dsimp only; rw [hj_eq, htoNat, heven]
            simp only [beq_self_eq_true, ↓reduceIte, hnode_eq, hdivL, hdivR]
        · have ⟨hsk, hauth⟩ := hRprop (by omega) (by omega)
          refine ⟨by simp [skVal, inLeft, hil, hsk], fun j => ?_⟩
          by_cases hj : j.val < h + 1
          · simp only [auth, hj, ↓reduceDIte, inLeft, hil, ↓reduceIte]
            exact hauth ⟨j.val, hj⟩
          · have hj_eq : j.val = h + 1 := by omega
            simp only [auth, hj, ↓reduceDIte, inLeft, hil, ↓reduceIte]
            dsimp only [forsAuthSource]
            rw [dif_neg (by omega)]
            have hnode_eq : targetLeaf / 2 ^ (h + 1) = (startPair + 2 ^ h) / 2 ^ h := by
              obtain ⟨q, rfl⟩ := hdvd
              have hmul : 2 ^ (h + 1) * q = 2 ^ h * (2 * q) := by rw [pow_succ]; ring
              have hlo_eq : (2 * q + 1) * 2 ^ (h + 1) = 2 * (2 ^ (h + 1) * q + 2 ^ h) := by rw [pow_succ]; ring
              have hlo : (2 * q + 1) * 2 ^ (h + 1) ≤ targetLeaf := by rw [hlo_eq]; omega
              have hhi : targetLeaf < (2 * q + 1 + 1) * 2 ^ (h + 1) := by
                have : (2 * q + 1 + 1) * 2 ^ (h + 1) = 2 * (2 ^ (h + 1) * q + 2 ^ (h + 1)) := by ring
                omega
              have h1 : targetLeaf / 2 ^ (h + 1) = 2 * q + 1 := Nat.div_eq_of_lt_le hlo hhi
              have h2 : (2 ^ (h + 1) * q + 2 ^ h) / 2 ^ h = 2 * q + 1 := by
                rw [Nat.add_div_right _ (Nat.two_pow_pos h), hmul,
                  Nat.mul_div_cancel_left _ (Nat.two_pow_pos h)]
              omega
            have hodd : ((targetLeaf / 2 ^ (h + 1)) % 2 == 0) = false := by
              rw [hnode_eq, hdivR]; exact beq_false_of_ne (by omega)
            congr 1; congr 1
            have : ∀ (a b : Fin 14) (ha : a = b)
                (x : Fin (2 ^ (13 - a.val))) (y : Fin (2 ^ (13 - b.val))),
                x.val = y.val → W2PublicSite.forsNode pos t a x = W2PublicSite.forsNode pos t b y := by
              rintro a _ rfl x y hxy; exact congrArg _ (Fin.ext hxy)
            apply this _ _ (Fin.ext (by simp [hj_eq]))
            dsimp only; rw [hj_eq, htoNat, hodd]
            simp only [Bool.false_eq_true, ↓reduceIte, hnode_eq, hdivR, hdivL, Nat.add_sub_cancel]

private theorem eval_forsSignTrees_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (pos : BitVec 44) (h : Nat) (hh : h ≤ 13) (L : Fin 8 → Nat) (hL : ∀ t, L t < 2 * 2 ^ h) :
    ∀ (rem idx : Nat), idx + rem ≤ 8 →
      ∀ (roots : Fin 8 → Bytes 16) (sigs : ForsSigGen h),
        ∃ (roots' : Fin 8 → Bytes 16) (sigs' : ForsSigGen h),
          (simulateQ worldOracle (liftM (forsSignTreesGen h pos L sk rem idx roots sigs) :
            OracleComp World _)).run c = pure ((roots', sigs'), c) ∧
          (∀ j : Fin 8, j.val < idx → roots' j = roots j ∧ sigs' j = sigs j) ∧
          (∀ j : Fin 8, idx ≤ j.val → j.val < idx + rem →
            roots' j = g (.inr (.forsNode pos j ⟨h, by omega⟩ ⟨0, Nat.two_pow_pos _⟩)) ∧
            sigs' j = ⟨g (forsSkSource pos j (BitVec.ofNat 14 (L j))),
              fun k => g (forsAuthSource pos j (BitVec.ofNat 14 (L j)) ⟨k.val, by omega⟩)⟩) := by
  intro rem
  induction rem with
  | zero =>
      intro idx _ roots sigs
      refine ⟨roots, sigs, ?_, fun _ _ => ⟨rfl, rfl⟩, fun j h1 h2 => by omega⟩
      simp only [forsSignTreesGen, liftM_pure, simulateQ_pure, StateT.run_pure]
  | succ rem ih =>
      intro idx hsum roots sigs
      have h8 : idx < 8 := by omega
      let t : Fin 8 := ⟨idx, h8⟩
      have hL' : L t < 2 ^ 14 := Nat.lt_of_lt_of_le (hL t)
        (by rw [show 2 * 2 ^ h = 2 ^ (h + 1) by rw [pow_succ]; ring]
            exact Nat.pow_le_pow_right (by omega) (by omega))
      obtain ⟨auth, skVal, htree, hprop⟩ := eval_forsTree_planted hpl pos t (L t) h hh 0
        (dvd_zero _) (by rw [Nat.zero_add]; exact Nat.pow_le_pow_right (by omega) hh)
      have ⟨hsk, hauth⟩ := hprop (Nat.zero_le _) (by simpa using hL t)
      obtain ⟨roots', sigs', hrun, hkeep, hset⟩ := ih (idx + 1) (by omega)
        (fun k => if k.val == idx then
          g (.inr (.forsNode pos t ⟨h, by omega⟩ ⟨0 / 2 ^ h, by simp⟩)) else roots k)
        (fun k => if k.val == idx then ⟨skVal, auth⟩ else sigs k)
      refine ⟨roots', sigs', ?_, fun j hj => ?_, fun j hj1 hj2 => ?_⟩
      · simp only [forsSignTreesGen, h8, ↓reduceDIte]
        refine run_world_bind htree ?_
        exact hrun
      · have hk := hkeep j (by omega)
        have hne : (j.val == idx) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hk
        exact hk
      · by_cases heq : j.val = idx
        · have hk := hkeep j (by omega)
          have hjt : j = t := Fin.ext heq
          subst hjt
          have hti : (t.val == idx) = true := beq_iff_eq.mpr rfl
          simp only [hti, ↓reduceIte] at hk
          refine ⟨hk.1.trans (by simp), hk.2.trans ?_⟩
          rw [hsk]
          congr 1
          funext k
          exact hauth k
        · exact hset j (by omega) (by omega)

private theorem eval_forsSign_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (pos : BitVec 44) (idxs : ForsIdx) :
    (simulateQ worldOracle (liftM (forsSign pos idxs sk) : OracleComp World _)).run c =
      pure ((g (.inr (.forsRoots pos)), forsMergeSig
        (fun t => ⟨g (forsSkSource pos t (idxs t)), fun j => g (forsAuthSource pos t (idxs t) j)⟩)
        (fun t => ⟨g (forsSkSource pos t (forsEffIdx t (idxs t))),
          fun j => g (forsAuthSource pos t (forsEffIdx t (idxs t)) j.castSucc)⟩)), c) := by
  have hK : FORS_K_LONG = 6 := rfl
  have hKS : FORS_K_SHORT = 2 := rfl
  obtain ⟨roots1, sigs1, hrun1, -, hset1⟩ := eval_forsSignTrees_planted hpl pos 13 (by omega)
    (forsIdxLong idxs) (fun t => by show (idxs t).toNat < 2 * 2 ^ 13; have := (idxs t).isLt; omega)
    FORS_K_LONG 0 (by rw [hK]; omega) (fun _ => 0#128) (fun _ => ⟨0#128, fun _ => 0#128⟩)
  obtain ⟨roots2, sigs2, hrun2, hkeep2, hset2⟩ := eval_forsSignTrees_planted hpl pos 12 (by omega)
    (forsIdxShort idxs)
    (fun t => by
      show (idxs t).toNat % 2 ^ 13 < 2 * 2 ^ 12
      have := Nat.mod_lt (idxs t).toNat (show 0 < 2 ^ 13 by decide); omega)
    FORS_K_SHORT FORS_K_LONG (by rw [hK, hKS]) roots1 (fun _ => ⟨0#128, fun _ => 0#128⟩)
  unfold forsSign
  refine run_world_bind hrun1 ?_
  refine run_world_bind hrun2 ?_
  have hnode : ∀ (j : Fin 8) (a b : Fin 14) (x : Fin (2 ^ (13 - a.val))) (y : Fin (2 ^ (13 - b.val))),
      a.val = b.val → x.val = y.val →
        (Sum.inr (W2PublicSite.forsNode pos j a x) : W2Source) = .inr (.forsNode pos j b y) := by
    rintro j a b x y hab hxy
    obtain rfl : a = b := Fin.ext hab
    obtain rfl : x = y := Fin.ext hxy
    rfl
  have hroots2 : roots2 = fun j : Fin 8 =>
      g (.inr (.forsNode pos j ⟨if j.val < 6 then 13 else 12, by split <;> omega⟩
        ⟨0, Nat.two_pow_pos _⟩)) := by
    funext j
    by_cases hj : j.val < 6
    · rw [(hkeep2 j (by rw [hK]; exact hj)).1, (hset1 j (Nat.zero_le _) (by rw [hK]; omega)).1]
      exact congrArg g (hnode j _ _ _ _ (by simp [hj]) rfl)
    · rw [(hset2 j (by rw [hK]; omega) (by rw [hK, hKS]; have := j.isLt; omega)).1]
      exact congrArg g (hnode j _ _ _ _ (by simp [hj]) rfl)
  have hroots : (simulateQ worldOracle (liftM (hashForsRoots pos roots2) :
      OracleComp World _)).run c = pure (g (.inr (.forsRoots pos)), c) := by
    rw [hroots2]
    unfold hashForsRoots
    have hq := hpl.site (.forsRoots pos)
    have hpar : w2QSite (.forsRoots pos) ((w2Parents (.forsRoots pos)).map g) =
        qForsRoots (pos48 pos) (fun j : Fin 8 => g (.inr (.forsNode pos j
          ⟨if j.val < 6 then 13 else 12, by split <;> omega⟩ ⟨0, Nat.two_pow_pos _⟩))) := by
      show qForsRoots (pos48 pos)
        (fun t : Fin 8 => ((w2Parents (.forsRoots pos)).map g).getD t.val 0#128) = _
      refine congrArg (qForsRoots (pos48 pos)) (funext fun j => ?_)
      unfold w2Parents
      rw [List.map_map]
      exact getD_map_finRange _ 0#128 j
    rw [hpar] at hq
    exact run_world_map trunc128 (run_world_hashQuery hq) (trunc128_combine128 _ _)
  refine run_world_bind hroots ?_
  have hsig : forsMergeSig sigs1 sigs2 = forsMergeSig
      (fun t => ⟨g (forsSkSource pos t (idxs t)), fun j => g (forsAuthSource pos t (idxs t) j)⟩)
      (fun t => ⟨g (forsSkSource pos t (forsEffIdx t (idxs t))),
        fun j => g (forsAuthSource pos t (forsEffIdx t (idxs t)) j.castSucc)⟩) := by
    funext j
    simp only [forsMergeSig, forsMergeSigGen]
    by_cases hj : j.val < 6
    · have hj' : j.val < FORS_K_LONG := by rw [hK]; exact hj
      rw [if_pos hj', if_pos hj', (hset1 j (Nat.zero_le _) (by rw [hK]; omega)).2]
      have hbv : BitVec.ofNat 14 (forsIdxLong idxs j) = idxs j := by
        apply BitVec.eq_of_toNat_eq; simp [forsIdxLong]
      simp only [hbv]
    · have hj' : ¬ j.val < FORS_K_LONG := by rw [hK]; exact hj
      rw [if_neg hj', if_neg hj',
        (hset2 j (by rw [hK]; omega) (by rw [hK, hKS]; have : j.val < 8 := j.isLt; omega)).2]
      have hbv : BitVec.ofNat 14 (forsIdxShort idxs j) = forsEffIdx j (idxs j) := by
        simp [forsIdxShort, forsEffIdx, hj]
      simp only [hbv]
      rfl
  simp only [liftM_pure, simulateQ_pure, StateT.run_pure]
  rw [hsig]

/-! #### 4b. Planted Evaluation of WOTS+C Chains, Leaves, XMSS Trees & Grinding -/

def wotsNodeSource (wid : W2WotsId) (ch : Fin 20) (k : Nat) (hk : k ≤ 63) : W2Source :=
  if h0 : k = 0 then
    .inl (.wots wid ⟨ch.val / 2, by omega⟩, ch.val % 2 == 1)
  else
    .inr (.chain wid ch ⟨k - 1, by omega⟩)

private theorem wotsNodeSource_sig (wid : W2WotsId) (dig : BitVec 256) (j : Fin 20) :
    wotsNodeSource wid j (wotsDigit dig j).toNat (by have := (wotsDigit dig j).isLt; omega) =
      wotsSigSource wid dig j := rfl

private theorem eval_wotsChainHarvest_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (wid : W2WotsId) (ch : Fin 20) (target : Nat) :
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
        have hpar : w2QSite (.chain wid ch ⟨start, hst_lt⟩)
            ((w2Parents (.chain wid ch ⟨start, hst_lt⟩)).map g) =
            qChain (layerByte wid.1) (addr48 wid.2.1.val) (addr16 wid.2.2.val) (addr16 ch.val)
              (addr16 start) (g (wotsNodeSource wid ch start (by omega))) := by
          rcases wid with ⟨l, tr, lf⟩
          dsimp only [w2QSite, w2Parents, wotsNodeSource]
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
    (wid : W2WotsId) (hd : Option (Fin 20 → BitVec 6)) :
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
    have hpar : w2QSite (.wotsPk wid) ((w2Parents (.wotsPk wid)).map g) =
        qWotsPk (layerByte wid.1) (addr48 wid.2.1.val) (addr16 wid.2.2.val)
          (fun j : Fin 20 => g (.inr (.chain wid j ⟨62, by omega⟩))) := by
      rcases wid with ⟨l, tr, lf⟩
      simp only [w2QSite, w2Parents, List.map_map]
      congr 1; funext j
      exact getD_map_finRange _ 0#128 j
    rw [hpar] at hq
    exact run_world_map trunc128 (run_world_hashQuery hq) (trunc128_combine128 _ _)
  refine ⟨sigOut, ?_, hsigOut⟩
  unfold wotsLeafGen
  refine run_world_bind hpairs (run_world_bind hpk ?_)
  cases hd <;> simp

def xmssNodeSource (l : Fin 5) (tr : W2TreeIdx l) (h startIdx : Nat)
    (hh : h ≤ layerHeight l) (hbd : startIdx + 2 ^ h ≤ 2 ^ layerHeight l) : W2Source :=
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
    (l : Fin 5) (tr : W2TreeIdx l) :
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
      have hpow2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ, Nat.mul_two]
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
        have hpar : w2QSite (.xmssNode l tr ⟨h, by omega⟩ ⟨startIdx / 2 ^ (h + 1), hidx_lt⟩)
            ((w2Parents (.xmssNode l tr ⟨h, by omega⟩ ⟨startIdx / 2 ^ (h + 1), hidx_lt⟩)).map g) =
            qXmssNode (layerByte l) (addr48 tr.val) (addr16 (h + 1)) (addr16 (startIdx / 2 ^ (h + 1)))
              (g (xmssNodeSource l tr h startIdx (by omega) (by omega)))
              (g (xmssNodeSource l tr h (startIdx + 2 ^ h) (by omega) (by omega))) := by
          cases h with
          | zero =>
              dsimp only [w2QSite, w2Parents, xmssNodeSource]
              simp only [↓reduceDIte, List.map_cons, List.map_nil, List.getD_cons_zero,
                List.getD_cons_succ]
              have h0L : 2 * (startIdx / 2 ^ (0 + 1)) = startIdx := by
                simpa [pow_zero] using hdivL.symm
              have h0R : 2 * (startIdx / 2 ^ (0 + 1)) + 1 = startIdx + 2 ^ 0 := by
                simpa [pow_zero] using hdivR.symm
              congr 2
              · exact congrArg (fun x => Sum.inr (W2PublicSite.wotsPk x))
                  (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext h0L))))
              · exact congrArg (fun x => Sum.inr (W2PublicSite.wotsPk x))
                  (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext h0R))))
          | succ h' =>
              dsimp only [w2QSite, w2Parents, xmssNodeSource]
              simp only [Nat.succ_ne_zero, ↓reduceDIte, List.map_cons, List.map_nil,
                List.getD_cons_zero, List.getD_cons_succ]
              congr 2
              · exact congrArg Sum.inr (congrArg (W2PublicSite.xmssNode l tr ⟨h', _⟩) (Fin.ext hdivL.symm))
              · exact congrArg Sum.inr (congrArg (W2PublicSite.xmssNode l tr ⟨h', _⟩) (Fin.ext hdivR.symm))
        rw [hpar] at hq
        exact run_world_map trunc128 (run_world_hashQuery hq) (by simp [xmssNodeSource])
      unfold xmssTreeRoot
      exact run_world_bind hL (run_world_bind hR hnode)

/-- `keygenCore sk` deterministically evaluates to `g w2PkSource` on any planted cache. -/
theorem eval_keygenCore_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c) :
    (simulateQ worldOracle (liftM (keygenCore sk) : OracleComp World PublicKey)).run c =
      pure (g w2PkSource, c) := by
  unfold keygenCore
  have h := eval_xmssTreeRoot_planted hpl (4 : Fin 5) ⟨0, by decide⟩ 8 (by decide) 0
    (dvd_zero _) (by decide)
  simpa [xmssNodeSource, w2PkSource] using h

private theorem eval_xmssTree_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (l : Fin 5) (tr : W2TreeIdx l) (targetLeaf : W2LeafIdx l) (dig : BitVec 256) :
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
      let wid : W2WotsId := ⟨l, tr, ⟨startIdx, hlf⟩⟩
      let hd := if startIdx == targetLeaf.val then some (wotsDigit dig) else none
      obtain ⟨sigVal, hgen, hsig⟩ := eval_wotsLeafGen_planted hpl wid hd
      refine ⟨Fin.elim0, hd.map (fun _ => sigVal), ?_, ?_⟩
      · unfold xmssTree
        refine run_world_bind hgen ?_
        simp [xmssNodeSource, wid]
      · intro h1 h2
        have heq : startIdx = targetLeaf.val := by omega
        have hhd : hd = some (wotsDigit dig) := by simp [hd, heq]
        have hlf_eq : (⟨startIdx, hlf⟩ : W2LeafIdx l) = targetLeaf := Fin.ext heq
        refine ⟨?_, fun j => Fin.elim0 j⟩
        simp only [hhd, Option.map_some, Option.some.injEq]
        funext j
        have h1' := hsig (wotsDigit dig) hhd j
        rw [wotsNodeSource_sig] at h1'
        simpa [wid, hlf_eq] using h1'
  | h + 1, hh, startIdx, hdvd, hbd => by
      have hdvdL : 2 ^ h ∣ startIdx := dvd_trans (pow_dvd_pow 2 (Nat.le_succ h)) hdvd
      have hdvdR : 2 ^ h ∣ startIdx + 2 ^ h := dvd_add hdvdL (dvd_refl _)
      have hpow2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ, Nat.mul_two]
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
        have hpar : w2QSite (.xmssNode l tr ⟨h, by omega⟩ ⟨startIdx / 2 ^ (h + 1), hidx_lt⟩)
            ((w2Parents (.xmssNode l tr ⟨h, by omega⟩ ⟨startIdx / 2 ^ (h + 1), hidx_lt⟩)).map g) =
            qXmssNode (layerByte l) (addr48 tr.val) (addr16 (h + 1)) (addr16 (startIdx / 2 ^ (h + 1)))
              (g (xmssNodeSource l tr h startIdx (by omega) (by omega)))
              (g (xmssNodeSource l tr h (startIdx + 2 ^ h) (by omega) (by omega))) := by
          cases h with
          | zero =>
              dsimp only [w2QSite, w2Parents, xmssNodeSource]
              simp only [↓reduceDIte, List.map_cons, List.map_nil, List.getD_cons_zero,
                List.getD_cons_succ]
              have h0L : 2 * (startIdx / 2 ^ (0 + 1)) = startIdx := by
                simpa [pow_zero] using hdivL.symm
              have h0R : 2 * (startIdx / 2 ^ (0 + 1)) + 1 = startIdx + 2 ^ 0 := by
                simpa [pow_zero] using hdivR.symm
              congr 2
              · exact congrArg (fun x => Sum.inr (W2PublicSite.wotsPk x))
                  (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext h0L))))
              · exact congrArg (fun x => Sum.inr (W2PublicSite.wotsPk x))
                  (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext h0R))))
          | succ h' =>
              dsimp only [w2QSite, w2Parents, xmssNodeSource]
              simp only [Nat.succ_ne_zero, ↓reduceDIte, List.map_cons, List.map_nil,
                List.getD_cons_zero, List.getD_cons_succ]
              congr 2
              · exact congrArg Sum.inr (congrArg (W2PublicSite.xmssNode l tr ⟨h', _⟩) (Fin.ext hdivL.symm))
              · exact congrArg Sum.inr (congrArg (W2PublicSite.xmssNode l tr ⟨h', _⟩) (Fin.ext hdivR.symm))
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
                    x.val = y.val → W2PublicSite.xmssNode l tr a x = W2PublicSite.xmssNode l tr b y := by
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
                    x.val = y.val → W2PublicSite.xmssNode l tr a x = W2PublicSite.xmssNode l tr b y := by
                  rintro a _ rfl x y hxy; exact congrArg _ (Fin.ext hxy)
                apply this _ _ (Fin.ext (by simp [hj_eq]))
                dsimp only; rw [hj_eq, hodd]
                simp only [Bool.false_eq_true, ↓reduceIte, hnode_eq, hdivR, hdivL, Nat.add_sub_cancel]

private theorem eval_wotsGrindLoop_planted {c : QueryCache HashSpec} (wid : W2WotsId)
    (msgRoot : Bytes 16) (rem : Nat) :
    ∀ (ctr : Nat) (ys : List (BitVec 256)),
      ValidWotsPrefixAux rem ys →
      (∀ (k : Nat) (z : BitVec 256), ys[k]? = some z →
        c (w2QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + k))) = some z) →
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
          have hq : c (w2QDigestC wid msgRoot (BitVec.ofNat 24 ctr)) = some y :=
            cache_eq_of_arg c (fun n => w2QDigestC wid msgRoot (BitVec.ofNat 24 n))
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
                c (w2QDigestC wid msgRoot (BitVec.ofNat 24 (ctr + 1 + k))) = some z := by
              intro k z hk
              exact cache_eq_of_arg c (fun n => w2QDigestC wid msgRoot (BitVec.ofNat 24 n))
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
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (pos : BitVec 44) (l : Fin 5) :
    ∃ n : Nat,
      (simulateQ worldOracle (liftM (htLayerSign l (layerHeight l) (layerTreeIdx pos l)
          (layerLeafIdx pos l) sk (g (w2ChildRoot (layerWotsId pos l)))) : OracleComp World _)).run c =
        pure (((wotsAcceptOfPrefix (wp (layerWotsId pos l))).map fun ⟨ctr, dig⟩ =>
          (g (.inr (.xmssNode l ⟨layerTreeIdx pos l, layerTreeIdx_lt pos l⟩
              ⟨layerHeight l - 1, by fin_cases l <;> decide⟩ ⟨0, by simp⟩)),
           ⟨ctr, fun j => g (wotsSigSource (layerWotsId pos l) dig j),
                 fun j => g (xmssAuthSource l ⟨layerTreeIdx pos l, layerTreeIdx_lt pos l⟩
                   ⟨layerLeafIdx pos l, layerLeafIdx_lt pos l⟩ j)⟩), n), c) := by
  let tr : W2TreeIdx l := ⟨layerTreeIdx pos l, layerTreeIdx_lt pos l⟩
  let lf : W2LeafIdx l := ⟨layerLeafIdx pos l, layerLeafIdx_lt pos l⟩
  let wid : W2WotsId := layerWotsId pos l
  let rootSrc : W2Source :=
    .inr (.xmssNode l tr ⟨layerHeight l - 1, by fin_cases l <;> decide⟩ ⟨0, by simp⟩)
  have hgrind : (simulateQ worldOracle (liftM (wotsGrind l tr.val lf.val
      (g (w2ChildRoot wid))) : OracleComp World _)).run c =
      pure ((wotsAcceptOfPrefix (wp wid), (wp wid).length), c) := by
    unfold wotsGrind
    have h0 := eval_wotsGrindLoop_planted wid (g (w2ChildRoot wid)) T_WOTS 0 (wp wid)
      (hwp wid) (fun k y hk =>
        cache_eq_of_arg c (fun n => w2QDigestC wid (g (w2ChildRoot wid)) (BitVec.ofNat 24 n))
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

private theorem childRoot_layer0 (pos : BitVec 44) :
    w2ChildRoot (layerWotsId pos (0 : Fin 5)) = .inr (.forsRoots pos) := by
  dsimp only [layerWotsId, w2ChildRoot]
  exact congrArg (fun x => Sum.inr (W2PublicSite.forsRoots x)) (w2PosOfWots0_pos pos)

private theorem childRoot_layer1 (pos : BitVec 44) :
    w2ChildRoot (layerWotsId pos (1 : Fin 5)) =
      .inr (.xmssNode (0 : Fin 5) ⟨layerTreeIdx pos (0 : Fin 5), layerTreeIdx_lt pos (0 : Fin 5)⟩
        ⟨layerHeight (0 : Fin 5) - 1, by decide⟩ ⟨0, by simp⟩) := by
  dsimp only [layerWotsId, w2ChildRoot]; congr 1; congr 1
  exact Fin.ext (w2ChildTreeIdx_pos pos ⟨0, by omega⟩)

private theorem childRoot_layer2 (pos : BitVec 44) :
    w2ChildRoot (layerWotsId pos (2 : Fin 5)) =
      .inr (.xmssNode (1 : Fin 5) ⟨layerTreeIdx pos (1 : Fin 5), layerTreeIdx_lt pos (1 : Fin 5)⟩
        ⟨layerHeight (1 : Fin 5) - 1, by decide⟩ ⟨0, by simp⟩) := by
  dsimp only [layerWotsId, w2ChildRoot]; congr 1; congr 1
  exact Fin.ext (w2ChildTreeIdx_pos pos ⟨1, by omega⟩)

private theorem childRoot_layer3 (pos : BitVec 44) :
    w2ChildRoot (layerWotsId pos (3 : Fin 5)) =
      .inr (.xmssNode (2 : Fin 5) ⟨layerTreeIdx pos (2 : Fin 5), layerTreeIdx_lt pos (2 : Fin 5)⟩
        ⟨layerHeight (2 : Fin 5) - 1, by decide⟩ ⟨0, by simp⟩) := by
  dsimp only [layerWotsId, w2ChildRoot]; congr 1; congr 1
  exact Fin.ext (w2ChildTreeIdx_pos pos ⟨2, by omega⟩)

private theorem childRoot_layer4 (pos : BitVec 44) :
    w2ChildRoot (layerWotsId pos (4 : Fin 5)) =
      .inr (.xmssNode (3 : Fin 5) ⟨layerTreeIdx pos (3 : Fin 5), layerTreeIdx_lt pos (3 : Fin 5)⟩
        ⟨layerHeight (3 : Fin 5) - 1, by decide⟩ ⟨0, by simp⟩) := by
  dsimp only [layerWotsId, w2ChildRoot]; congr 1; congr 1
  exact Fin.ext (w2ChildTreeIdx_pos pos ⟨3, by omega⟩)

/-- `signBodyCore` deterministically evaluates to `(w2SignBodyPlan wp pos idxs r powCtr).map (·.2 g)`
on any planted cache, without touching or mutating the cache! -/
theorem eval_signBodyCore_planted {sk g hi wp c} (hpl : ExtendsPlanted sk g hi wp c)
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (pos : BitVec 44) (idxs : ForsIdx)
    (r : Bytes 17) (powCtr : Bytes 4) :
    (simulateQ worldOracle (liftM (signBodyCore sk pos idxs r powCtr) :
      OracleComp World (Option (Bytes SIG_BYTES)))).run c =
      pure ((w2SignBodyPlan wp pos idxs r powCtr).map (fun p => p.2 g), c) := by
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
  refine run_world_bind (eval_forsSign_planted hpl pos idxs) ?_
  unfold htSign
  have hht : ∃ tot : Nat,
      (simulateQ worldOracle (liftM (htSign sk pos (g (.inr (.forsRoots pos)))) :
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
  unfold w2SignBodyPlan
  cases wotsAcceptOfPrefix (wp (layerWotsId pos 0)) <;> simp
  cases wotsAcceptOfPrefix (wp (layerWotsId pos 1)) <;> simp
  cases wotsAcceptOfPrefix (wp (layerWotsId pos 2)) <;> simp
  cases wotsAcceptOfPrefix (wp (layerWotsId pos 3)) <;> simp
  cases wotsAcceptOfPrefix (wp (layerWotsId pos 4)) <;> (simp; try rfl)

end ShrincsGolfCandidate.W2.Sec.Preplant

#print axioms ShrincsGolfCandidate.W2.Sec.Preplant.evalSPMF_planted_eq_empty
#print axioms ShrincsGolfCandidate.W2.Sec.Preplant.evalSPMF_tapeWorld_eq_world
#print axioms ShrincsGolfCandidate.W2.Sec.Preplant.evalSPMF_planted_tapeWorld_eq_world
#print axioms ShrincsGolfCandidate.W2.Sec.Preplant.eval_keygenCore_planted
#print axioms ShrincsGolfCandidate.W2.Sec.Preplant.eval_signBodyCore_planted

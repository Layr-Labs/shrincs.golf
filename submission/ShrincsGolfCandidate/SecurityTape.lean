import ShrincsGolfCandidate.SecurityHypertree

/-!
# Post-Winner Domain-5 Erasure & Exact Tape-Coupled Game (`SecurityTape.lean`)

Provides three key building blocks on top of `SecurityHypertree.prob_specSecurityExperiment_le_fastSign`:
1. **Post-Winner Domain-5 Erasure (`honCacheCore`):**
   Using the involution `swapPostDom5Equiv` and `SecurityPreplant.presample_query_cache`, erases all
   pre-planted Domain-5 entries `(hl, c)` with `c > winCtr hp hl` from `honCache hp hn sk`, leaving
   `honCacheCore hp hn sk`. Also provides `honCacheCore_extends_patch` so every `honCache_agrees_*`
   theorem from `SecurityHypertree` applies verbatim to any cache extending `honCacheCore hp hn sk`.
2. **Exact Tape-Coupled Game (`runTapeAdv`, `prob_specSecurityExperiment_le_tape`):**
   Couples each signing call's `grindPow` to a fresh uniform `TapeRow` from `tape ← $ᵗ Tape` via
   `SecurityPreplant.sameDist_patchRow_uniform` with ZERO probability loss (`SameDist`).
3. **Query Payload Extractors & `verifySpec_queryAddr_inBounds`:**
   Clean extractors for Domains 0, 1, 2, 4, 6, 9, and proof that every query in
   `queryTrace hash (verifySpec ...)` with `queryAddr q = some a` has valid in-bounds `TreeAddr`.
-/

namespace ShrincsGolfCandidate.SecurityTape

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
  ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec
  ShrincsGolfCandidate.SpecCorrectness ShrincsGolfCandidate.SpecCounts
  ShrincsGolfCandidate.FiniteTable ShrincsGolfCandidate.Completeness
  ShrincsGolfCandidate.SecurityOccupancy ShrincsGolfCandidate.SecurityContradiction
  ShrincsGolfCandidate.SecurityPreplant ShrincsGolfCandidate.SecurityHypertree

abbrev Tape := Fin LIFETIME → TapeRow

attribute [local irreducible] grindPowLoop pubGrindWotsLoop

/-! ### 1. Post-Winner Domain-5 Erasure (`winCtr`, `patchPostDom5`, `honCacheCore`) -/

/-- Winning counter index for `hl` under `hp` (`WOTS_MAX_CTR` if `pubGrindWots` fails). -/
def winCtr (hp : PubTable) (hl : HtLeafAddr) : Nat :=
  match pubGrindWots hp hl with
  | some (wctr, _) => wctr.toNat
  | none => WOTS_MAX_CTR

theorem pubGrindWotsLoop_spec (hp : PubTable) (hl : HtLeafAddr) :
    ∀ (rem ctr : Nat), ctr + rem = WOTS_MAX_CTR →
      (∀ p, pubGrindWotsLoop hp hl rem ctr = some p →
        ctr ≤ p.1.toNat ∧ p.1.toNat < WOTS_MAX_CTR ∧
        ∃ hc : p.1.toNat < WOTS_MAX_CTR,
          p.2 = hashLoNode (hp (.dom5 (hl, ⟨p.1.toNat, hc⟩))) ∧
          wotsDigitSum p.2 = WOTS_TARGET ∧
          ∀ c : Fin WOTS_MAX_CTR, ctr ≤ c.val → c.val < p.1.toNat →
            wotsDigitSum (hashLoNode (hp (.dom5 (hl, c)))) ≠ WOTS_TARGET) ∧
      (pubGrindWotsLoop hp hl rem ctr = none →
        ∀ c : Fin WOTS_MAX_CTR, ctr ≤ c.val →
          wotsDigitSum (hashLoNode (hp (.dom5 (hl, c)))) ≠ WOTS_TARGET) := by
  intro rem
  induction rem with
  | zero =>
    intro ctr hsum
    refine ⟨fun p hp' => by simp [pubGrindWotsLoop] at hp', fun _ c hc => by have := c.isLt; omega⟩
  | succ rem ih =>
    intro ctr hsum
    have hctr : ctr < WOTS_MAX_CTR := by omega
    have hlt16 : ctr < 2 ^ 16 := by dsimp [WOTS_MAX_CTR] at hctr; omega
    have htoNat : (BitVec.ofNat 16 ctr).toNat = ctr := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt16]
    have hstep : pubGrindWotsLoop hp hl (rem + 1) ctr =
        let d := hashLoNode (hp (.dom5 (hl, ⟨ctr, hctr⟩)))
        if wotsDigitSum d == WOTS_TARGET then some (BitVec.ofNat 16 ctr, d)
        else pubGrindWotsLoop hp hl rem (ctr + 1) := by
      rw [pubGrindWotsLoop.eq_2, dif_pos hctr]
    by_cases hhit : wotsDigitSum (hashLoNode (hp (.dom5 (hl, ⟨ctr, hctr⟩)))) = WOTS_TARGET
    · have hbeq : (wotsDigitSum (hashLoNode (hp (.dom5 (hl, ⟨ctr, hctr⟩)))) == WOTS_TARGET) = true :=
        beq_iff_eq.mpr hhit
      rw [hstep]; dsimp only; rw [if_pos hbeq]
      refine ⟨fun p hp' => ?_, fun h => by cases h⟩
      cases hp'
      refine ⟨by rw [htoNat], by rw [htoNat]; exact hctr, by rw [htoNat]; exact hctr, ?_, hhit, ?_⟩
      · exact congrArg (fun c => hashLoNode (hp (.dom5 (hl, c)))) (Fin.ext htoNat.symm)
      · intro c hc1 hc2; rw [htoNat] at hc2; omega
    · have hbeq : (wotsDigitSum (hashLoNode (hp (.dom5 (hl, ⟨ctr, hctr⟩)))) == WOTS_TARGET) = false :=
        beq_false_of_ne hhit
      rw [hstep]; dsimp only; rw [if_neg (by simp [hbeq])]
      have hrec := ih (ctr + 1) (by omega)
      refine ⟨fun p hp' => ?_, fun hn c hc => ?_⟩
      · obtain ⟨h1, h2, hc', hval, htgt, hprev⟩ := hrec.1 p hp'
        refine ⟨by omega, h2, hc', hval, htgt, fun c hc1 hc2 => ?_⟩
        by_cases he : c.val = ctr
        · have hfe : c = ⟨ctr, hctr⟩ := Fin.ext he; subst hfe; exact hhit
        · exact hprev c (by omega) hc2
      · by_cases he : c.val = ctr
        · have hfe : c = ⟨ctr, hctr⟩ := Fin.ext he; subst hfe; exact hhit
        · exact hrec.2 hn c (by omega)

theorem dom5_lt_winCtr_ne (hp : PubTable) (hl : HtLeafAddr) (wctr : BitVec 16) (d : Node)
    (hgw : pubGrindWots hp hl = some (wctr, d)) (c : Fin WOTS_MAX_CTR) (hlt : c.val < wctr.toNat) :
    hashLoNode (hp (.dom5 (hl, c))) ≠ d := by
  obtain ⟨_, _, _, _, htgt, hprev⟩ := (pubGrindWotsLoop_spec hp hl WOTS_MAX_CTR 0 (Nat.zero_add _)).1 _ hgw
  intro heq
  have hne := hprev c (Nat.zero_le _) hlt
  rw [heq] at hne
  exact hne htgt

theorem pubGrindWotsLoop_congr (hp₁ hp₂ : PubTable) (hl : HtLeafAddr)
    (hagree : ∀ c : Fin WOTS_MAX_CTR, c.val ≤ winCtr hp₁ hl →
      hp₁ (.dom5 (hl, c)) = hp₂ (.dom5 (hl, c))) :
    ∀ (rem ctr : Nat), ctr + rem = WOTS_MAX_CTR →
      ctr ≤ winCtr hp₁ hl →
      (pubGrindWotsLoop hp₁ hl rem ctr = pubGrindWots hp₁ hl) →
      pubGrindWotsLoop hp₂ hl rem ctr = pubGrindWotsLoop hp₁ hl rem ctr := by
  intro rem
  induction rem with
  | zero => intro ctr _ _ _; rw [pubGrindWotsLoop.eq_1, pubGrindWotsLoop.eq_1]
  | succ rem ih =>
    intro ctr hsum hle heq
    have hctr : ctr < WOTS_MAX_CTR := by omega
    rw [pubGrindWotsLoop.eq_2, dif_pos hctr, pubGrindWotsLoop.eq_2, dif_pos hctr]
    have hsame : hp₂ (.dom5 (hl, ⟨ctr, hctr⟩)) = hp₁ (.dom5 (hl, ⟨ctr, hctr⟩)) :=
      (hagree ⟨ctr, hctr⟩ hle).symm
    dsimp only
    rw [hsame]
    by_cases hhit : wotsDigitSum (hashLoNode (hp₁ (.dom5 (hl, ⟨ctr, hctr⟩)))) = WOTS_TARGET
    · have hbeq : (wotsDigitSum (hashLoNode (hp₁ (.dom5 (hl, ⟨ctr, hctr⟩)))) == WOTS_TARGET) = true :=
        beq_iff_eq.mpr hhit
      rw [if_pos hbeq, if_pos hbeq]
    · have hbeq : (wotsDigitSum (hashLoNode (hp₁ (.dom5 (hl, ⟨ctr, hctr⟩)))) == WOTS_TARGET) = false :=
        beq_false_of_ne hhit
      rw [if_neg (by simp [hbeq]), if_neg (by simp [hbeq])]
      have hnext_eq : pubGrindWotsLoop hp₁ hl rem (ctr + 1) = pubGrindWots hp₁ hl := by
        rw [← heq, pubGrindWotsLoop.eq_2, dif_pos hctr]
        dsimp only
        rw [if_neg (by simp [hbeq])]
      have hle_next : ctr + 1 ≤ winCtr hp₁ hl := by
        unfold winCtr
        cases hg : pubGrindWots hp₁ hl with
        | none => dsimp only; omega
        | some p =>
          rw [hg] at hnext_eq
          obtain ⟨h1, _, _, _, _, _⟩ :=
            (pubGrindWotsLoop_spec hp₁ hl rem (ctr + 1) (by omega)).1 p hnext_eq
          exact h1
      exact ih (ctr + 1) (by omega) hle_next hnext_eq

/-- Replace every post-winner Domain-5 entry `(hl, c)` (`c > winCtr hp hl`) in `hp` with `post (hl, c)`. -/
def patchPostDom5 (hp : PubTable) (post : WotsDigestAddr → BitVec 256) : PubTable
  | .dom5 (hl, c) => if winCtr hp hl < c.val then post (hl, c) else hp (.dom5 (hl, c))
  | a => hp a

theorem pubGrindWots_patchPostDom5 (hp : PubTable) (post : WotsDigestAddr → BitVec 256) (hl : HtLeafAddr) :
    pubGrindWots (patchPostDom5 hp post) hl = pubGrindWots hp hl := by
  unfold pubGrindWots
  refine pubGrindWotsLoop_congr hp (patchPostDom5 hp post) hl ?_ WOTS_MAX_CTR 0 (Nat.zero_add _)
    (Nat.zero_le _) rfl
  intro c hc
  simp [patchPostDom5, Nat.not_lt.mpr hc]

theorem winCtr_patchPostDom5 (hp : PubTable) (post : WotsDigestAddr → BitVec 256) (hl : HtLeafAddr) :
    winCtr (patchPostDom5 hp post) hl = winCtr hp hl := by
  unfold winCtr; rw [pubGrindWots_patchPostDom5]

theorem pubForsNodeVal_patchPostDom5 (hp : PubTable) (post : WotsDigestAddr → BitVec 256)
    (pos : ForsPos) (t : Fin FORS_TREES) (h : Nat) (hh : h ≤ FORS_HEIGHT)
    (idx : Nat) (hidx : idx < 2 ^ (FORS_HEIGHT - h)) :
    pubForsNodeVal (patchPostDom5 hp post) pos t h hh idx hidx =
      pubForsNodeVal hp pos t h hh idx hidx := by
  cases h <;> rfl

theorem pubForsRoot_patchPostDom5 (hp : PubTable) (post : WotsDigestAddr → BitVec 256) (pos : ForsPos) :
    pubForsRoot (patchPostDom5 hp post) pos = pubForsRoot hp pos := rfl

theorem pubXmssNodeVal_patchPostDom5 (hp : PubTable) (post : WotsDigestAddr → BitVec 256)
    (l : Fin HT_LAYERS) (tree : Fin (2 ^ (HT_HEIGHT - layerShift l.val - layerHp l.val)))
    (h : Nat) (hh : h ≤ layerHp l.val) (idx : Nat) (hidx : idx < 2 ^ (layerHp l.val - h)) :
    pubXmssNodeVal (patchPostDom5 hp post) l tree h hh idx hidx =
      pubXmssNodeVal hp l tree h hh idx hidx := by
  cases h <;> rfl

theorem pubPk_patchPostDom5 (hp : PubTable) (post : WotsDigestAddr → BitVec 256) :
    pubPk (patchPostDom5 hp post) = pubPk hp := rfl

theorem pubChildRoot_patchPostDom5 (hp : PubTable) (post : WotsDigestAddr → BitVec 256) (hl : HtLeafAddr) :
    pubChildRoot (patchPostDom5 hp post) hl = pubChildRoot hp hl := by
  rcases hl with ⟨l, tree, leaf⟩
  unfold pubChildRoot; dsimp only
  split_ifs <;> [exact pubForsRoot_patchPostDom5 ..; exact pubXmssNodeVal_patchPostDom5 ..]

theorem makeSigOpt_patchPostDom5 (hp : PubTable) (post : WotsDigestAddr → BitVec 256)
    (hn : NodeTable) (r : Node) (gCtr : BitVec 32) (dig : BitVec 256) :
    makeSigOpt (patchPostDom5 hp post) hn r gCtr dig = makeSigOpt hp hn r gCtr dig := by
  unfold makeSigOpt
  dsimp only
  simp_rw [pubGrindWots_patchPostDom5]
  split
  · congr 1
  · rfl

theorem fastSign_patchPostDom5 (hp : PubTable) (post : WotsDigestAddr → BitVec 256)
    (hn : NodeTable) (sk : SecretKey) (msg : Message) :
    fastSign (patchPostDom5 hp post) hn sk msg = fastSign hp hn sk msg := by
  unfold fastSign
  rw [pubPk_patchPostDom5]
  refine bind_congr fun r => bind_congr fun mHash => bind_congr fun gp => ?_
  cases gp with
  | none => rfl
  | some p =>
    rcases p with ⟨gCtr, dig⟩
    dsimp only
    rw [makeSigOpt_patchPostDom5]

/-- Involution swapping post-winner Domain-5 entries between `hp` and `post`. -/
def swapPostDom5 : PubTable × (WotsDigestAddr → BitVec 256) → PubTable × (WotsDigestAddr → BitVec 256)
  | (hp, post) =>
    (patchPostDom5 hp post,
     fun (hl, c) => if winCtr hp hl < c.val then hp (.dom5 (hl, c)) else post (hl, c))

theorem swapPostDom5_involutive (p : PubTable × (WotsDigestAddr → BitVec 256)) :
    swapPostDom5 (swapPostDom5 p) = p := by
  rcases p with ⟨hp, post⟩
  refine Prod.ext (funext fun a => ?_) (funext fun ⟨hl, c⟩ => ?_)
  · cases a with
    | dom5 x =>
      rcases x with ⟨hl, c⟩
      dsimp only [swapPostDom5, patchPostDom5]
      rw [winCtr_patchPostDom5]
      split_ifs <;> rfl
    | dom6 _ | dom7 _ | dom8 _ | dom9End _ | dom10 _ | dom11 _ => rfl
  · dsimp only [swapPostDom5, patchPostDom5]
    rw [winCtr_patchPostDom5]
    split_ifs <;> rfl

def swapPostDom5Equiv :
    (PubTable × (WotsDigestAddr → BitVec 256)) ≃ (PubTable × (WotsDigestAddr → BitVec 256)) where
  toFun := swapPostDom5
  invFun := swapPostDom5
  left_inv := swapPostDom5_involutive
  right_inv := swapPostDom5_involutive

theorem sameDist_patchPostDom5 :
    SameDist
      (do
        let hp ← ($ᵗ PubTable : ProbComp PubTable)
        let post ← ($ᵗ (WotsDigestAddr → BitVec 256) : ProbComp (WotsDigestAddr → BitVec 256))
        pure (patchPostDom5 hp post))
      ($ᵗ PubTable : ProbComp PubTable) := by
  intro hp0
  rw [probOutput_bind_eq_tsum]
  simp only [probOutput_bind_eq_tsum, probOutput_uniformSample, probOutput_pure]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod' (f := fun p : PubTable × (WotsDigestAddr → BitVec 256) =>
    (Fintype.card PubTable : ENNReal)⁻¹ *
      ((Fintype.card (WotsDigestAddr → BitVec 256) : ENNReal)⁻¹ *
        if hp0 = patchPostDom5 p.1 p.2 then 1 else 0))]
  rw [← Equiv.tsum_eq swapPostDom5Equiv]
  simp only [swapPostDom5Equiv, Equiv.coe_fn_mk]
  have hfst : ∀ p : PubTable × (WotsDigestAddr → BitVec 256),
      patchPostDom5 (swapPostDom5 p).1 (swapPostDom5 p).2 = p.1 := fun p =>
    congrArg Prod.fst (swapPostDom5_involutive p)
  simp_rw [hfst]
  rw [ENNReal.tsum_prod']
  have hinner : ∀ hp : PubTable,
      (∑' _post : WotsDigestAddr → BitVec 256,
        ((Fintype.card PubTable : ENNReal)⁻¹ *
          ((Fintype.card (WotsDigestAddr → BitVec 256) : ENNReal)⁻¹ *
            if hp0 = hp then 1 else 0))) =
      (Fintype.card PubTable : ENNReal)⁻¹ * if hp0 = hp then 1 else 0 := by
    intro hp
    rw [ENNReal.tsum_mul_left, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc (Fintype.card (WotsDigestAddr → BitVec 256) : ENNReal),
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_mul]
  simp_rw [hinner]
  rw [tsum_eq_single hp0 (fun hp hne => by rw [if_neg (Ne.symm hne), mul_zero])]
  rw [if_pos rfl, mul_one]

/-- Predicate keeping every `HonAddr` except post-winner Domain-5 entries `(hl, c)` with `c > winCtr hp hl`. -/
def keepHon (hp : PubTable) : HonAddr → Bool
  | .dom5 (hl, c) => decide (c.val ≤ winCtr hp hl)
  | _ => true

/-- `honQ sk (honEquiv (patchPostDom5 hp post, hn)) a` does NOT depend on `post` for ANY `a : HonAddr`! -/
theorem honQ_patchPostDom5 (hp : PubTable) (post : WotsDigestAddr → BitVec 256)
    (hn : NodeTable) (sk : SecretKey) (a : HonAddr) :
    honQ sk (honEquiv (patchPostDom5 hp post, hn)) a = honQ sk (honEquiv (hp, hn)) a := by
  apply honQ_dep
  intro b hrank
  cases b with
  | dom1 _ | dom2 _ | dom6 _ | dom7 _ | dom8 _ | dom9 _ | dom10 _ | dom11 _ => rfl
  | dom5 x =>
    have hmax : ∀ z : HonAddr, honRank z ≤ 160 := fun z => by
      cases z with
      | dom1 _ | dom2 _ | dom6 _ | dom8 _ | dom10 _ | dom5 _ => dsimp [honRank]; decide
      | dom7 y =>
        rcases y with ⟨_, _, h, _⟩
        dsimp [honRank]
        have hlt : h.val < 13 := h.isLt
        omega
      | dom9 y =>
        dsimp [honRank]
        have := y.2.isLt
        have hm : wotsMaxDigit y.1.2.val ≤ 127 := by unfold wotsMaxDigit; split_ifs <;> decide
        omega
      | dom11 y =>
        dsimp [honRank]
        have := y.2.2.1.isLt
        have hm : layerHp y.1.val ≤ 9 := by unfold layerHp; split_ifs <;> decide
        omega
    have h160 : honRank (.dom5 x) = 160 := rfl
    have := hmax a
    omega

/-- Pre-planted honest hypertree cache with post-winner Domain-5 entries omitted. -/
noncomputable def honCacheCore (hp : PubTable) (hn : NodeTable) (sk : SecretKey) :
    QueryCache HashSpec :=
  populateHashCache (honList.filter (keepHon hp)) (honQ sk) (honEquiv (hp, hn)) ∅

theorem honCacheCore_apply_kept (hp : PubTable) (hn : NodeTable) (sk : SecretKey) (a : HonAddr)
    (hkeep : keepHon hp a = true) :
    honCacheCore hp hn sk (honQ sk (honEquiv (hp, hn)) a) = some (honEquiv (hp, hn) a) := by
  unfold honCacheCore
  set f := honEquiv (hp, hn)
  have hnd : (honList.filter (keepHon hp)).Nodup := honList_nodup.filter _
  have hmem : a ∈ honList.filter (keepHon hp) := List.mem_filter.mpr ⟨mem_honList a, hkeep⟩
  have hgen : ∀ (L : List HonAddr) (init : QueryCache HashSpec),
      L.Nodup → a ∈ L → populateHashCache L (honQ sk) f init (honQ sk f a) = some (f a) := by
    intro L
    induction L with
    | nil => intro _ _ h; cases h
    | cons b rest ih =>
      intro init hndL hmL
      simp only [populateHashCache, List.foldl_cons]
      have hndR := (List.nodup_cons.mp hndL).2
      have hbm := (List.nodup_cons.mp hndL).1
      rcases List.mem_cons.mp hmL with rfl | hr
      · have hpres : ∀ (L' : List HonAddr) (c : QueryCache HashSpec),
            c (honQ sk f a) = some (f a) → (∀ x ∈ L', honQ sk f x ≠ honQ sk f a) →
            populateHashCache L' (honQ sk) f c (honQ sk f a) = some (f a) := by
          intro L'
          induction L' with
          | nil => intro c hc _; exact hc
          | cons y ys ihy =>
            intro c hc hne
            simp only [populateHashCache, List.foldl_cons]
            refine ihy _ ?_ (fun z hz => hne z (List.mem_cons_of_mem _ hz))
            have hny : honQ sk f a ≠ honQ sk f y := Ne.symm (hne y (List.mem_cons_self ..))
            simp [QueryCache.cacheQuery, hny, hc]
        exact hpres rest (init.cacheQuery (honQ sk f a) (f a)) (by simp [QueryCache.cacheQuery])
          (fun x hx heq => hbm ((honQ_inj sk f x a heq) ▸ hx))
      · exact ih (init.cacheQuery (honQ sk f b) (f b)) hndR hr
  exact hgen _ ∅ hnd hmem

theorem honCacheCore_apply_none (hp : PubTable) (hn : NodeTable) (sk : SecretKey) (q : Query)
    (hnot : ∀ a : HonAddr, keepHon hp a = true → honQ sk (honEquiv (hp, hn)) a ≠ q) :
    honCacheCore hp hn sk q = none := by
  unfold honCacheCore
  set f := honEquiv (hp, hn)
  have hgen : ∀ (L : List HonAddr) (init : QueryCache HashSpec),
      init q = none → (∀ a ∈ L, honQ sk f a ≠ q) →
      populateHashCache L (honQ sk) f init q = none := by
    intro L
    induction L with
    | nil => intro init hi _; exact hi
    | cons b rest ih =>
      intro init hi hn'
      simp only [populateHashCache, List.foldl_cons]
      refine ih _ ?_ (fun x hx => hn' x (List.mem_cons_of_mem _ hx))
      have hne : q ≠ honQ sk f b := Ne.symm (hn' b (List.mem_cons_self ..))
      simp [QueryCache.cacheQuery, hne, hi]
  exact hgen _ ∅ rfl (fun a ha => hnot a (List.mem_filter.mp ha).2)

/-- Any cache `c` extending `honCacheCore hp hn sk` induces a patched `hp1 = patchPostDom5 hp post_c`
whose full `honCache hp1 hn sk` agrees with `hashOfCache c`! -/
theorem honCacheCore_extends_patch (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (c : QueryCache HashSpec) (hext : CacheExtends (honCacheCore hp hn sk) c) :
    let post : WotsDigestAddr → BitVec 256 := fun x =>
      hashOfCache c (honQ sk (honEquiv (hp, hn)) (.dom5 x))
    (honCache (patchPostDom5 hp post) hn sk).AgreesWithFn (hashOfCache c) := by
  intro post q v hq
  by_cases hex : ∃ a : HonAddr, honQ sk (honEquiv (patchPostDom5 hp post, hn)) a = q
  · obtain ⟨a, rfl⟩ := hex
    rw [honCache_apply_honQ] at hq
    cases hq
    rw [honQ_patchPostDom5]
    by_cases hk : keepHon hp a = true
    · have hval : honEquiv (patchPostDom5 hp post, hn) a = honEquiv (hp, hn) a := by
        cases a with
        | dom5 x =>
          rcases x with ⟨hl, ctr⟩
          dsimp only [keepHon] at hk; rw [decide_eq_true_eq] at hk
          change patchPostDom5 hp post (.dom5 (hl, ctr)) = hp (.dom5 (hl, ctr))
          simp [patchPostDom5, Nat.not_lt.mpr hk]
        | dom1 _ | dom2 _ | dom6 _ | dom7 _ | dom8 _ | dom9 _ | dom10 _ | dom11 _ => rfl
      rw [hval]
      have hc := hext _ _ (honCacheCore_apply_kept hp hn sk a hk)
      unfold hashOfCache
      rw [hc]; rfl
    · cases a with
      | dom5 x =>
        rcases x with ⟨hl, ctr⟩
        dsimp only [keepHon] at hk; rw [decide_eq_true_eq] at hk
        have hlt : winCtr hp hl < ctr.val := by omega
        change hashOfCache c (honQ sk (honEquiv (hp, hn)) (.dom5 (hl, ctr))) =
          patchPostDom5 hp post (.dom5 (hl, ctr))
        simp [patchPostDom5, hlt, post]
      | dom1 _ | dom2 _ | dom6 _ | dom7 _ | dom8 _ | dom9 _ | dom10 _ | dom11 _ =>
        exact absurd rfl hk
  · push Not at hex
    rw [honCache_apply_none _ _ _ _ hex] at hq
    cases hq

/-- Generic coordinate-update invariance for uniform function tables (proved abstractly to avoid
unfolding concrete `Fintype` instances). -/
theorem sameDist_update_fun {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Nonempty β] [SampleableType β] [SampleableType (α → β)]
    (hcard_fn : ∀ f : α → β, Pr[= f | ($ᵗ (α → β) : ProbComp (α → β))] = (Fintype.card (α → β) : ENNReal)⁻¹)
    (hcard_b : ∀ v : β, Pr[= v | ($ᵗ β : ProbComp β)] = (Fintype.card β : ENNReal)⁻¹)
    (a_last : α) :
    SameDist
      (($ᵗ (α → β) : ProbComp (α → β)) >>= fun g =>
        ($ᵗ β : ProbComp β) >>= fun v => pure (Function.update g a_last v))
      ($ᵗ (α → β) : ProbComp (α → β)) := by
  intro g0
  rw [probOutput_bind_eq_tsum]
  simp_rw [probOutput_bind_eq_tsum, probOutput_pure, hcard_fn, hcard_b]
  have hinner : ∀ g : α → β,
      (∑' v : β, (Fintype.card β : ENNReal)⁻¹ * if g0 = Function.update g a_last v then 1 else 0) =
      if (∀ x, x ≠ a_last → g x = g0 x) then (Fintype.card β : ENNReal)⁻¹ else 0 := by
    intro g
    by_cases hag : ∀ x, x ≠ a_last → g x = g0 x
    · rw [if_pos hag]
      have hiff : ∀ v : β, (g0 = Function.update g a_last v) ↔ v = g0 a_last := by
        intro v
        constructor
        · intro h; have := congrFun h a_last; simpa using this.symm
        · intro h; subst h; funext x
          by_cases hx : x = a_last
          · subst hx; exact (Function.update_self x _ g).symm
          · rw [Function.update_of_ne hx]; exact (hag x hx).symm
      simp_rw [hiff]
      rw [tsum_eq_single (g0 a_last) (fun v hv => by rw [if_neg hv, mul_zero])]
      rw [if_pos rfl, mul_one]
    · rw [if_neg hag]
      refine ENNReal.tsum_eq_zero.mpr fun v => ?_
      have hne : g0 ≠ Function.update g a_last v := by
        intro h; apply hag; intro x hx
        have := congrFun h x; rw [Function.update_of_ne hx] at this; exact this.symm
      rw [if_neg hne, mul_zero]
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_left, tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcardS : (Finset.univ.filter fun g : α → β => ∀ x, x ≠ a_last → g x = g0 x).card = Fintype.card β := by
    have hbij : (Finset.univ.filter fun g : α → β => ∀ x, x ≠ a_last → g x = g0 x).card =
        (Finset.univ : Finset β).card := by
      apply Finset.card_bij (fun g _ => g a_last)
      · intro _ _; exact Finset.mem_univ _
      · intro g₁ hg₁ g₂ hg₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
        funext x
        by_cases hx : x = a_last
        · subst hx; exact heq
        · rw [hg₁ x hx, hg₂ x hx]
      · intro v _
        refine ⟨Function.update g0 a_last v, ?_, Function.update_self a_last v g0⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro x hx; exact Function.update_of_ne hx v g0
    rw [hbij, Finset.card_univ]
  rw [hcardS, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _), mul_one]

/-- Erasing all post-winner Domain-5 entries from `honCache` preserves `SameDist` for any computation
invariant under `patchPostDom5`. -/
theorem sameDist_honCache_eq_core {α : Type} (hn : NodeTable) (sk : SecretKey)
    (f : PubTable → OracleComp World α)
    (hinv : ∀ hp post, f (patchPostDom5 hp post) = f hp) :
    SameDist
      (($ᵗ PubTable : ProbComp PubTable) >>= fun hp => runWorld (honCache hp hn sk) (f hp))
      (($ᵗ PubTable : ProbComp PubTable) >>= fun hp => runWorld (honCacheCore hp hn sk) (f hp)) := by
  have h1 : SameDist
      (($ᵗ PubTable : ProbComp PubTable) >>= fun hp => runWorld (honCache hp hn sk) (f hp))
      (($ᵗ PubTable : ProbComp PubTable) >>= fun hp =>
        ($ᵗ (WotsDigestAddr → BitVec 256) : ProbComp (WotsDigestAddr → BitVec 256)) >>= fun post =>
          runWorld (honCache (patchPostDom5 hp post) hn sk) (f hp)) := by
    refine (sameDist_patchPostDom5.symm.bind_left (fun hp => runWorld (honCache hp hn sk) (f hp))).trans ?_
    simp only [bind_assoc, pure_bind]
    refine SameDist.bind_right _ fun hp => SameDist.bind_right _ fun post => ?_
    rw [hinv hp post]
    exact SameDist.refl _
  refine h1.trans (SameDist.bind_right _ fun hp => ?_)
  -- Write `honCache (patchPostDom5 hp post) hn sk` as populating the dropped `dom5` list on top of `honCacheCore`!
  let Ldrop : List WotsDigestAddr :=
    (Finset.univ.filter fun x : WotsDigestAddr => winCtr hp x.1 < x.2.val).toList
  have hLdrop_nd : Ldrop.Nodup := Finset.nodup_toList _
  have hLdrop_mem : ∀ x : WotsDigestAddr, x ∈ Ldrop ↔ winCtr hp x.1 < x.2.val := fun x => by
    simp [Ldrop]
  let qDom5 : WotsDigestAddr → Query := fun x => honQ sk (honEquiv (hp, hn)) (.dom5 x)
  have hqDom5_inj : ∀ x y : WotsDigestAddr, qDom5 x = qDom5 y → x = y := fun x y h => by
    have := honQ_inj sk (honEquiv (hp, hn)) (.dom5 x) (.dom5 y) h
    cases this; rfl
  have hcache_eq : ∀ post : WotsDigestAddr → BitVec 256,
      honCache (patchPostDom5 hp post) hn sk =
        populateHashCache Ldrop (fun _ x => qDom5 x) post (honCacheCore hp hn sk) := by
    intro post
    funext q
    by_cases hex : ∃ a : HonAddr, honQ sk (honEquiv (hp, hn)) a = q
    · obtain ⟨a, rfl⟩ := hex
      have hq' := honQ_patchPostDom5 hp post hn sk a
      rw [← hq', honCache_apply_honQ]
      by_cases hk : keepHon hp a = true
      · have hval : honEquiv (patchPostDom5 hp post, hn) a = honEquiv (hp, hn) a := by
          cases a with
          | dom5 x =>
            rcases x with ⟨hl, ctr⟩
            dsimp only [keepHon] at hk; rw [decide_eq_true_eq] at hk
            change patchPostDom5 hp post (.dom5 (hl, ctr)) = hp (.dom5 (hl, ctr))
            simp [patchPostDom5, Nat.not_lt.mpr hk]
          | dom1 _ | dom2 _ | dom6 _ | dom7 _ | dom8 _ | dom9 _ | dom10 _ | dom11 _ => rfl
        rw [hval]
        have hpres : ∀ (L : List WotsDigestAddr) (c : QueryCache HashSpec),
            c (honQ sk (honEquiv (hp, hn)) a) = some (honEquiv (hp, hn) a) →
            (∀ x ∈ L, qDom5 x ≠ honQ sk (honEquiv (hp, hn)) a) →
            populateHashCache L (fun _ x => qDom5 x) post c (honQ sk (honEquiv (hp, hn)) a) =
              some (honEquiv (hp, hn) a) := by
          intro L
          induction L with
          | nil => intro c hc _; exact hc
          | cons y ys ihy =>
            intro c hc hne
            simp only [populateHashCache, List.foldl_cons]
            refine ihy _ ?_ (fun z hz => hne z (List.mem_cons_of_mem _ hz))
            have hny : honQ sk (honEquiv (hp, hn)) a ≠ qDom5 y := Ne.symm (hne y (List.mem_cons_self ..))
            simp [QueryCache.cacheQuery, hny, hc]
        rw [hq']
        symm
        refine hpres Ldrop (honCacheCore hp hn sk) (honCacheCore_apply_kept hp hn sk a hk) ?_
        intro x hx heq
        have hax := honQ_inj sk (honEquiv (hp, hn)) (.dom5 x) a heq
        subst hax
        have hlt := (hLdrop_mem x).mp hx
        dsimp only [keepHon] at hk; rw [decide_eq_true_eq] at hk
        omega
      · cases a with
        | dom5 x =>
          rcases x with ⟨hl, ctr⟩
          dsimp only [keepHon] at hk; rw [decide_eq_true_eq] at hk
          have hlt : winCtr hp hl < ctr.val := by omega
          have hmemx : (hl, ctr) ∈ Ldrop := (hLdrop_mem (hl, ctr)).mpr hlt
          have hval : honEquiv (patchPostDom5 hp post, hn) (.dom5 (hl, ctr)) = post (hl, ctr) := by
            change patchPostDom5 hp post (.dom5 (hl, ctr)) = post (hl, ctr)
            simp [patchPostDom5, hlt]
          rw [hval, hq']
          have hgen : ∀ (L : List WotsDigestAddr) (init : QueryCache HashSpec),
              L.Nodup → (hl, ctr) ∈ L →
              populateHashCache L (fun _ y => qDom5 y) post init (qDom5 (hl, ctr)) = some (post (hl, ctr)) := by
            intro L
            induction L with
            | nil => intro _ _ h; cases h
            | cons y ys ihy =>
              intro init hndL hmL
              simp only [populateHashCache, List.foldl_cons]
              have hndR := (List.nodup_cons.mp hndL).2
              have hym := (List.nodup_cons.mp hndL).1
              rcases List.mem_cons.mp hmL with rfl | hr
              · have hpres : ∀ (L' : List WotsDigestAddr) (c : QueryCache HashSpec),
                    c (qDom5 (hl, ctr)) = some (post (hl, ctr)) →
                    (∀ z ∈ L', qDom5 z ≠ qDom5 (hl, ctr)) →
                    populateHashCache L' (fun _ z => qDom5 z) post c (qDom5 (hl, ctr)) =
                      some (post (hl, ctr)) := by
                  intro L'
                  induction L' with
                  | nil => intro c hc _; exact hc
                  | cons z zs ihz =>
                    intro c hc hne
                    simp only [populateHashCache, List.foldl_cons]
                    refine ihz _ ?_ (fun w hw => hne w (List.mem_cons_of_mem _ hw))
                    have hnz : qDom5 (hl, ctr) ≠ qDom5 z := Ne.symm (hne z (List.mem_cons_self ..))
                    simp [QueryCache.cacheQuery, hnz, hc]
                exact hpres ys (init.cacheQuery (qDom5 (hl, ctr)) (post (hl, ctr)))
                  (by simp [QueryCache.cacheQuery])
                  (fun z hz heq => hym ((hqDom5_inj z (hl, ctr) heq) ▸ hz))
              · exact ihy (init.cacheQuery (qDom5 y) (post y)) hndR hr
          exact (hgen Ldrop (honCacheCore hp hn sk) hLdrop_nd hmemx).symm
        | dom1 _ | dom2 _ | dom6 _ | dom7 _ | dom8 _ | dom9 _ | dom10 _ | dom11 _ =>
          exact absurd rfl hk
    · push Not at hex
      have hex' : ∀ a : HonAddr, honQ sk (honEquiv (patchPostDom5 hp post, hn)) a ≠ q := fun a => by
        rw [honQ_patchPostDom5]; exact hex a
      rw [honCache_apply_none _ _ _ _ hex']
      have hnone : ∀ (L : List WotsDigestAddr) (c : QueryCache HashSpec),
          c q = none → (∀ x ∈ L, qDom5 x ≠ q) →
          populateHashCache L (fun _ x => qDom5 x) post c q = none := by
        intro L
        induction L with
        | nil => intro c hc _; exact hc
        | cons x xs ihx =>
          intro c hc hne
          simp only [populateHashCache, List.foldl_cons]
          refine ihx _ ?_ (fun y hy => hne y (List.mem_cons_of_mem _ hy))
          have hnx : q ≠ qDom5 x := Ne.symm (hne x (List.mem_cons_self ..))
          simp [QueryCache.cacheQuery, hnx, hc]
      symm
      exact hnone Ldrop (honCacheCore hp hn sk)
        (honCacheCore_apply_none hp hn sk q (fun a _ => hex a))
        (fun x _ => hex (.dom5 x))
  simp_rw [hcache_eq]
  -- Direct list pre-sampling on `WotsDigestAddr` (no `Fintype` instance mismatch!)
  have hlist : ∀ (qOf : WotsDigestAddr → Query)
      (hqinj : ∀ x y, qOf x = qOf y → x = y) (oa : OracleComp World α)
      (init : QueryCache HashSpec) (L : List WotsDigestAddr),
      L.Nodup → (∀ x ∈ L, init (qOf x) = none) →
      SameDist
        (($ᵗ (WotsDigestAddr → BitVec 256) : ProbComp (WotsDigestAddr → BitVec 256)) >>= fun g =>
          runWorld (populateHashCache L (fun _ x => qOf x) g init) oa)
        (runWorld init oa) := by
    intro qOf hqinj oa init L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ _
      simp only [populateHashCache, List.foldl_nil]
      exact SameDist.bind_const _ _
    | append_singleton L' a_last ih =>
      intro hnd hnone
      have hnd' : L'.Nodup := (List.nodup_append.mp hnd).1
      have hnotmem : a_last ∉ L' := fun h =>
        (List.nodup_append.mp hnd).2.2 a_last h a_last (List.mem_singleton_self _) rfl
      have hupd : SameDist
          (($ᵗ (WotsDigestAddr → BitVec 256) : ProbComp (WotsDigestAddr → BitVec 256)) >>= fun g =>
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
              pure (Function.update g a_last v))
          ($ᵗ (WotsDigestAddr → BitVec 256) : ProbComp (WotsDigestAddr → BitVec 256)) :=
        sameDist_update_fun (α := WotsDigestAddr) (β := BitVec 256)
          (probOutput_uniformSample (WotsDigestAddr → BitVec 256))
          (probOutput_uniformSample (BitVec 256)) a_last
      refine (hupd.symm.bind_left _).trans ?_
      simp only [bind_assoc, pure_bind]
      have hstep : ∀ (g : WotsDigestAddr → BitVec 256),
          SameDist
            (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
              runWorld (populateHashCache (L' ++ [a_last]) (fun _ x => qOf x)
                (Function.update g a_last v) init) oa)
            (runWorld (populateHashCache L' (fun _ x => qOf x) g init) oa) := by
        intro g
        have hpop : ∀ v : BitVec 256,
            populateHashCache (L' ++ [a_last]) (fun _ x => qOf x) (Function.update g a_last v) init =
              (populateHashCache L' (fun _ x => qOf x) g init).cacheQuery (qOf a_last) v := by
          intro v
          simp only [populateHashCache, List.foldl_append, List.foldl_cons, List.foldl_nil,
            Function.update_self]
          congr 1
          have hcongr : ∀ (M : List WotsDigestAddr) (c : QueryCache HashSpec), a_last ∉ M →
              M.foldl (fun acc x => acc.cacheQuery (qOf x) (Function.update g a_last v x)) c =
                M.foldl (fun acc x => acc.cacheQuery (qOf x) (g x)) c := by
            intro M
            induction M with
            | nil => intro c _; rfl
            | cons y ys ihy =>
              intro c hnm
              simp only [List.foldl_cons]
              have hne : y ≠ a_last := fun h => hnm (h ▸ List.mem_cons_self ..)
              rw [Function.update_of_ne hne]
              exact ihy _ (fun h => hnm (List.mem_cons_of_mem _ h))
          exact hcongr L' init hnotmem
        simp_rw [hpop]
        have hnone_last : populateHashCache L' (fun _ x => qOf x) g init (qOf a_last) = none := by
          have hgen : ∀ (M : List WotsDigestAddr) (c : QueryCache HashSpec),
              c (qOf a_last) = none → (∀ x ∈ M, qOf x ≠ qOf a_last) →
              populateHashCache M (fun _ x => qOf x) g c (qOf a_last) = none := by
            intro M
            induction M with
            | nil => intro c hc _; exact hc
            | cons y ys ihy =>
              intro c hc hne
              simp only [populateHashCache, List.foldl_cons]
              refine ihy _ ?_ (fun z hz => hne z (List.mem_cons_of_mem _ hz))
              have hny : qOf a_last ≠ qOf y := Ne.symm (hne y (List.mem_cons_self ..))
              simp [QueryCache.cacheQuery, hny, hc]
          exact hgen L' init (hnone a_last (List.mem_append_right _ (List.mem_singleton_self _)))
            (fun x hx heq => hnotmem (hqinj x a_last heq ▸ hx))
        exact presample_query_cache oa (qOf a_last) _ hnone_last
      exact (SameDist.bind_right _ hstep).trans
        (ih hnd' (fun x hx => hnone x (List.mem_append_left _ hx)))
  refine hlist qDom5 hqDom5_inj (f hp) (honCacheCore hp hn sk) Ldrop hLdrop_nd ?_
  intro x hx
  have hlt := (hLdrop_mem x).mp hx
  apply honCacheCore_apply_none
  intro a hk heq
  have ha := honQ_inj sk (honEquiv (hp, hn)) a (.dom5 x) heq
  subst ha
  dsimp only [keepHon] at hk; rw [decide_eq_true_eq] at hk
  omega

attribute [irreducible] honCacheCore

/-! ### 2. Exact Tape-Coupled Game (`runGrindPowTape`, `runTapeAdv`, `prob_specSecurityExperiment_le_tape`) -/

/-- Default tape row used only for out-of-range slots (unreachable under `capSign LIFETIME`). -/
def defaultTapeRow : TapeRow :=
  (⟨0, by positivity⟩, fun _ => ⟨0, by positivity⟩)

/-- Tape-coupled execution of `grindPowLoop r mHash rem ctr` under hash budget `B` and cache `c`,
passing `(res, B', c')` to continuation `k`. -/
def runGrindPowTapeAux (row : TapeRow) (r : Node) (mHash : BitVec 256) :
    Nat → Nat → Nat → QueryCache HashSpec →
    (Option (BitVec 32 × BitVec 256) → Nat → QueryCache HashSpec → ProbComp Bool) → ProbComp Bool
  | 0, _, B, c, k => k none B c
  | rem + 1, ctr, B, c, k =>
    match B with
    | 0 => pure false
    | B' + 1 =>
      let q := qMsgDigest ctr r mHash
      match c q with
      | some v =>
        if powOk v then k (some (BitVec.ofNat 32 ctr, v)) B' c
        else runGrindPowTapeAux row r mHash rem (ctr + 1) B' c k
      | none => do
        let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
        let v' := if powOk v then patchRow v row else v
        let c' := c.cacheQuery q v'
        if powOk v' then k (some (BitVec.ofNat 32 ctr, v')) B' c'
        else runGrindPowTapeAux row r mHash rem (ctr + 1) B' c' k

/-- Exact `SameDist` equivalence between `runGrindPowTapeAux` (averaged over `row ← $ᵗ TapeRow`)
and plain `runWorld c (cutWorld B (liftM (grindPowLoop r mHash rem ctr) >>= cont))`. -/
theorem runGrindPowTapeAux_sameDist (r : Node) (mHash : BitVec 256) :
    ∀ (rem ctr B : Nat) (c : QueryCache HashSpec)
      (cont : Option (BitVec 32 × BitVec 256) → OracleComp World Bool),
      SameDist
        (($ᵗ TapeRow : ProbComp TapeRow) >>= fun row =>
          runGrindPowTapeAux row r mHash rem ctr B c
            (fun res B' c' => runWorld c' (cutWorld B' (cont res))))
        (runWorld c (cutWorld B (liftM (grindPowLoop r mHash rem ctr) >>= cont))) := by
  intro rem
  induction rem with
  | zero =>
    intro ctr B c cont
    simp only [runGrindPowTapeAux, grindPowLoop, liftM_pure, pure_bind]
    exact SameDist.bind_const ($ᵗ TapeRow) _
  | succ rem ih =>
    intro ctr B c cont
    have hgrind : (liftM (grindPowLoop r mHash (rem + 1) ctr) : OracleComp World _) >>= cont =
        worldQuery (Sum.inr (qMsgDigest ctr r mHash)) >>= fun v =>
          if powOk v then cont (some (BitVec.ofNat 32 ctr, v))
          else (liftM (grindPowLoop r mHash rem (ctr + 1)) : OracleComp World _) >>= cont := by
      rw [grindPowLoop.eq_2]
      unfold queryH
      rw [liftM_bind, bind_assoc]
      refine bind_congr fun v => ?_
      split_ifs <;> simp only [liftM_pure, pure_bind]
    rw [hgrind]
    cases B with
    | zero =>
      simp only [runGrindPowTapeAux, cutWorld_query_inr_zero, runWorld_pure]
      exact SameDist.bind_const ($ᵗ TapeRow) _
    | succ B' =>
      rw [cutWorld_query_inr_succ, runWorld_query_inr]
      cases hc : c (qMsgDigest ctr r mHash) with
      | some v =>
        simp only [runGrindPowTapeAux, hc]
        split_ifs with hp
        · exact SameDist.bind_const ($ᵗ TapeRow) _
        · exact ih (ctr + 1) B' c cont
      | none =>
        simp only [runGrindPowTapeAux, hc]
        -- Commute `row` and `v`, apply `ih` on the `!powOk v` branch, then apply `sameDist_patchRow_uniform`!
        refine (SameDist.bind_comm ($ᵗ TapeRow) ($ᵗ BitVec 256) _).trans ?_
        have hbranch : ∀ v : BitVec 256,
            SameDist
              (($ᵗ TapeRow : ProbComp TapeRow) >>= fun row =>
                let v' := if powOk v then patchRow v row else v
                let c' := c.cacheQuery (qMsgDigest ctr r mHash) v'
                if powOk v' then runWorld c' (cutWorld B' (cont (some (BitVec.ofNat 32 ctr, v'))))
                else runGrindPowTapeAux row r mHash rem (ctr + 1) B' c'
                  (fun res B'' c'' => runWorld c'' (cutWorld B'' (cont res))))
              (($ᵗ TapeRow : ProbComp TapeRow) >>= fun row =>
                let v' := if powOk v then patchRow v row else v
                let c' := c.cacheQuery (qMsgDigest ctr r mHash) v'
                runWorld c' (cutWorld B' (if powOk v' then cont (some (BitVec.ofNat 32 ctr, v'))
                  else (liftM (grindPowLoop r mHash rem (ctr + 1)) : OracleComp World _) >>= cont))) := by
          intro v
          by_cases hp : powOk v = true
          · refine SameDist.bind_right _ fun row => ?_
            have hp' : powOk (patchRow v row) = true := by rw [patchRow_powOk, hp]
            simp only [hp, ↓reduceIte, hp']
            exact SameDist.refl _
          · have hpf : powOk v = false := Bool.eq_false_iff.mpr hp
            simp only [hpf, Bool.false_eq_true, ↓reduceIte]
            refine (ih (ctr + 1) B' (c.cacheQuery (qMsgDigest ctr r mHash) v) cont).trans ?_
            exact (SameDist.bind_const ($ᵗ TapeRow) _).symm
        refine (SameDist.bind_right _ hbranch).trans ?_
        have hbind :
            (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
              ($ᵗ TapeRow : ProbComp TapeRow) >>= fun row =>
                let v' := if powOk v then patchRow v row else v
                let c' := c.cacheQuery (qMsgDigest ctr r mHash) v'
                runWorld c' (cutWorld B' (if powOk v' then cont (some (BitVec.ofNat 32 ctr, v'))
                  else (liftM (grindPowLoop r mHash rem (ctr + 1)) : OracleComp World _) >>= cont))) =
            ((do
              let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
              let row ← ($ᵗ TapeRow : ProbComp TapeRow)
              pure (if powOk v then patchRow v row else v)) >>= fun v' =>
              let c' := c.cacheQuery (qMsgDigest ctr r mHash) v'
              runWorld c' (cutWorld B' (if powOk v' then cont (some (BitVec.ofNat 32 ctr, v'))
                else (liftM (grindPowLoop r mHash rem (ctr + 1)) : OracleComp World _) >>= cont))) := by
          simp only [bind_assoc, pure_bind]
        rw [hbind]
        exact sameDist_patchRow_uniform.bind_left _

private theorem pull_tape_runGrindPowTapeAux (row : TapeRow) (r0 : Node) (mH : BitVec 256) :
    ∀ (rem ctr B0 : Nat) (c0 : QueryCache HashSpec)
      (k1 : Tape → Option (BitVec 32 × BitVec 256) → Nat → QueryCache HashSpec → ProbComp Bool)
      (k2 : Option (BitVec 32 × BitVec 256) → Nat → QueryCache HashSpec → ProbComp Bool),
      (∀ res B' c', SameDist (($ᵗ Tape : ProbComp Tape) >>= fun t => k1 t res B' c') (k2 res B' c')) →
      SameDist
        (($ᵗ Tape : ProbComp Tape) >>= fun t => runGrindPowTapeAux row r0 mH rem ctr B0 c0 (k1 t))
        (runGrindPowTapeAux row r0 mH rem ctr B0 c0 k2) := by
  intro rem
  induction rem with
  | zero => intro ctr B0 c0 k1 k2 hk; exact hk none B0 c0
  | succ rem ihr =>
    intro ctr B0 c0 k1 k2 hk
    cases B0 with
    | zero => exact SameDist.bind_const ($ᵗ Tape) (pure false)
    | succ B0' =>
      cases hc0 : c0 (qMsgDigest ctr r0 mH) with
      | some v =>
        simp only [runGrindPowTapeAux, hc0]
        split_ifs
        · exact hk _ B0' c0
        · exact ihr (ctr + 1) B0' c0 k1 k2 hk
      | none =>
        simp only [runGrindPowTapeAux, hc0]
        refine (SameDist.bind_comm ($ᵗ Tape) ($ᵗ BitVec 256) _).trans ?_
        refine SameDist.bind_right _ fun v => ?_
        by_cases hp : powOk v = true
        · have hp' : powOk (patchRow v row) = true := by rw [patchRow_powOk, hp]
          simp only [hp, ↓reduceIte, hp']
          exact hk _ B0' _
        · have hpf : powOk v = false := Bool.eq_false_iff.mpr hp
          simp only [hpf, Bool.false_eq_true, ↓reduceIte]
          exact ihr (ctr + 1) B0' _ k1 k2 hk

attribute [local irreducible] runGrindPowTapeAux

/-- Helper converting the `grindPow` result into the final encoded signature continuation. -/
private def wrapFastSignCont (hp : PubTable) (hn : NodeTable) (v0 : BitVec 256)
    (k : Option (Bytes Params.sizes.signature) → Nat → QueryCache HashSpec → ProbComp Bool) :
    Option (BitVec 32 × BitVec 256) → Nat → QueryCache HashSpec → ProbComp Bool :=
  fun gp B3 c3 =>
    match gp with
    | none => k none B3 c3
    | some (gCtr, dig) => k ((makeSigOpt hp hn (hashLoNode v0) gCtr dig).map encodeSig) B3 c3

/-- Second stage of `runFastSignTape` (after `qPrfMsg` has returned `v0` and updated cache `c1`). -/
def runFastSignTapeStep1 (hp : PubTable) (hn : NodeTable) (row : TapeRow)
    (msg : Message) (v0 : BitVec 256) (B1 : Nat) (c1 : QueryCache HashSpec)
    (k : Option (Bytes Params.sizes.signature) → Nat → QueryCache HashSpec → ProbComp Bool) :
    ProbComp Bool :=
  match B1 with
  | 0 => pure false
  | B2 + 1 =>
    match c1 (qPrehash (pubPk hp) msg) with
    | some mHash =>
      runGrindPowTapeAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2 c1 (wrapFastSignCont hp hn v0 k)
    | none => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mHash =>
      runGrindPowTapeAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
        (c1.cacheQuery (qPrehash (pubPk hp) msg) mHash) (wrapFastSignCont hp hn v0 k)

/-- Tape-coupled execution of `fastSign hp hn sk msg` for a single `TapeRow`. -/
def runFastSignTape (hp : PubTable) (hn : NodeTable) (sk : SecretKey) (row : TapeRow)
    (msg : Message) (B : Nat) (c : QueryCache HashSpec)
    (k : Option (Bytes Params.sizes.signature) → Nat → QueryCache HashSpec → ProbComp Bool) :
    ProbComp Bool :=
  match B with
  | 0 => pure false
  | B1 + 1 =>
    match c (qPrfMsg sk msg) with
    | some v0 => runFastSignTapeStep1 hp hn row msg v0 B1 c k
    | none => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v0 =>
        runFastSignTapeStep1 hp hn row msg v0 B1 (c.cacheQuery (qPrfMsg sk msg) v0) k

private theorem runFastSignTapeStep1_sameDist (hp : PubTable) (hn : NodeTable)
    (msg : Message) (v0 : BitVec 256) (B1 : Nat) (c1 : QueryCache HashSpec)
    (cont : Option (Bytes Params.sizes.signature) → OracleComp World Bool) :
    SameDist
      (($ᵗ TapeRow : ProbComp TapeRow) >>= fun row =>
        runFastSignTapeStep1 hp hn row msg v0 B1 c1
          (fun res B' c' => runWorld c' (cutWorld B' (cont res))))
      (runWorld c1 (cutWorld B1 (worldQuery (Sum.inr (qPrehash (pubPk hp) msg)) >>= fun mHash =>
        (liftM (grindPowLoop (hashLoNode v0) mHash POW_MAX_CTR 0) : OracleComp World _) >>= fun gp =>
          match gp with
          | none => cont none
          | some (gCtr, dig) => cont ((makeSigOpt hp hn (hashLoNode v0) gCtr dig).map encodeSig)))) := by
  let cont' : Option (BitVec 32 × BitVec 256) → OracleComp World Bool := fun gp =>
    match gp with
    | none => cont none
    | some (gCtr, dig) => cont ((makeSigOpt hp hn (hashLoNode v0) gCtr dig).map encodeSig)
  cases B1 with
  | zero =>
    simp only [runFastSignTapeStep1, cutWorld_query_inr_zero, runWorld_pure]
    exact SameDist.bind_const ($ᵗ TapeRow) _
  | succ B2 =>
    rw [cutWorld_query_inr_succ, runWorld_query_inr]
    have hfn : wrapFastSignCont hp hn v0 (fun res B' c' => runWorld c' (cutWorld B' (cont res))) =
        (fun gp B3 c3 => runWorld c3 (cutWorld B3 (cont' gp))) :=
      funext fun gp => funext fun B3 => funext fun c3 => by
        unfold wrapFastSignCont; cases gp <;> rfl
    cases hc1 : c1 (qPrehash (pubPk hp) msg) with
    | some mHash =>
      simp only [runFastSignTapeStep1, hc1, hfn]
      exact runGrindPowTapeAux_sameDist (hashLoNode v0) mHash POW_MAX_CTR 0 B2 c1 cont'
    | none =>
      simp only [runFastSignTapeStep1, hc1, hfn]
      refine (SameDist.bind_comm ($ᵗ TapeRow) ($ᵗ BitVec 256) _).trans ?_
      exact SameDist.bind_right _ fun mHash =>
        runGrindPowTapeAux_sameDist (hashLoNode v0) mHash POW_MAX_CTR 0 B2
          (c1.cacheQuery (qPrehash (pubPk hp) msg) mHash) cont'

private theorem pull_tape_runFastSignTapeStep1 (hp : PubTable) (hn : NodeTable)
    (row : TapeRow) (msg : Message) (v0 : BitVec 256) (B1 : Nat) (c1 : QueryCache HashSpec)
    (k1 : Tape → Option (Bytes Params.sizes.signature) → Nat → QueryCache HashSpec → ProbComp Bool)
    (k2 : Option (Bytes Params.sizes.signature) → Nat → QueryCache HashSpec → ProbComp Bool)
    (hk : ∀ res B' c', SameDist (($ᵗ Tape : ProbComp Tape) >>= fun t => k1 t res B' c') (k2 res B' c')) :
    SameDist
      (($ᵗ Tape : ProbComp Tape) >>= fun t => runFastSignTapeStep1 hp hn row msg v0 B1 c1 (k1 t))
      (runFastSignTapeStep1 hp hn row msg v0 B1 c1 k2) := by
  have hk_gp : ∀ gp B3 c3,
      SameDist (($ᵗ Tape : ProbComp Tape) >>= fun t => wrapFastSignCont hp hn v0 (k1 t) gp B3 c3)
        (wrapFastSignCont hp hn v0 k2 gp B3 c3) := by
    intro gp B3 c3; unfold wrapFastSignCont; cases gp with
    | none => exact hk none B3 c3
    | some p => exact hk _ B3 c3
  cases B1 with
  | zero =>
    simp only [runFastSignTapeStep1]
    exact SameDist.bind_const ($ᵗ Tape) (pure false)
  | succ B2 =>
    cases hc1 : c1 (qPrehash (pubPk hp) msg) with
    | some mHash =>
      simp only [runFastSignTapeStep1, hc1]
      exact pull_tape_runGrindPowTapeAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2 c1
        (fun t => wrapFastSignCont hp hn v0 (k1 t)) (wrapFastSignCont hp hn v0 k2) hk_gp
    | none =>
      simp only [runFastSignTapeStep1, hc1]
      refine (SameDist.bind_comm ($ᵗ Tape) ($ᵗ BitVec 256) _).trans ?_
      exact SameDist.bind_right _ fun mHash =>
        pull_tape_runGrindPowTapeAux row (hashLoNode v0) mHash POW_MAX_CTR 0 B2
          (c1.cacheQuery (qPrehash (pubPk hp) msg) mHash)
          (fun t => wrapFastSignCont hp hn v0 (k1 t)) (wrapFastSignCont hp hn v0 k2) hk_gp

attribute [local irreducible] runFastSignTapeStep1

theorem runFastSignTape_sameDist (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (msg : Message) (B : Nat) (c : QueryCache HashSpec)
    (cont : Option (Bytes Params.sizes.signature) → OracleComp World Bool) :
    SameDist
      (($ᵗ TapeRow : ProbComp TapeRow) >>= fun row =>
        runFastSignTape hp hn sk row msg B c
          (fun res B' c' => runWorld c' (cutWorld B' (cont res))))
      (runWorld c (cutWorld B (liftM (fastSign hp hn sk msg) >>= cont))) := by
  have hfast : (liftM (fastSign hp hn sk msg) : OracleComp World _) >>= cont =
      worldQuery (Sum.inr (qPrfMsg sk msg)) >>= fun v0 =>
        worldQuery (Sum.inr (qPrehash (pubPk hp) msg)) >>= fun mHash =>
          (liftM (grindPowLoop (hashLoNode v0) mHash POW_MAX_CTR 0) : OracleComp World _) >>= fun gp =>
            match gp with
            | none => cont none
            | some (gCtr, dig) => cont ((makeSigOpt hp hn (hashLoNode v0) gCtr dig).map encodeSig) := by
    unfold fastSign hashNode queryH grindPow
    simp only [map_eq_bind_pure_comp, liftM_bind, bind_assoc, pure_bind, Function.comp_apply]
    refine bind_congr fun v0 => bind_congr fun mHash => bind_congr fun gp => ?_
    cases gp with
    | none => simp
    | some p =>
      rcases p with ⟨gCtr, dig⟩
      dsimp only
      cases hm : makeSigOpt hp hn (hashLoNode v0) gCtr dig <;> simp [Option.map]
  rw [hfast]
  cases B with
  | zero =>
    simp only [runFastSignTape, cutWorld_query_inr_zero, runWorld_pure]
    exact SameDist.bind_const ($ᵗ TapeRow) _
  | succ B1 =>
    rw [cutWorld_query_inr_succ, runWorld_query_inr]
    cases hc : c (qPrfMsg sk msg) with
    | some v0 =>
      simp only [runFastSignTape, hc]
      exact runFastSignTapeStep1_sameDist hp hn msg v0 B1 c cont
    | none =>
      simp only [runFastSignTape, hc]
      refine (SameDist.bind_comm ($ᵗ TapeRow) ($ᵗ BitVec 256) _).trans ?_
      exact SameDist.bind_right _ fun v0 =>
        runFastSignTapeStep1_sameDist hp hn msg v0 B1 (c.cacheQuery (qPrfMsg sk msg) v0) cont

private theorem pull_tape_runFastSignTape (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (row : TapeRow) (msg : Message) (B : Nat) (c : QueryCache HashSpec)
    (k1 : Tape → Option (Bytes Params.sizes.signature) → Nat → QueryCache HashSpec → ProbComp Bool)
    (k2 : Option (Bytes Params.sizes.signature) → Nat → QueryCache HashSpec → ProbComp Bool)
    (hk : ∀ res B' c', SameDist (($ᵗ Tape : ProbComp Tape) >>= fun t => k1 t res B' c') (k2 res B' c')) :
    SameDist
      (($ᵗ Tape : ProbComp Tape) >>= fun t => runFastSignTape hp hn sk row msg B c (k1 t))
      (runFastSignTape hp hn sk row msg B c k2) := by
  cases B with
  | zero =>
    simp only [runFastSignTape]
    exact SameDist.bind_const ($ᵗ Tape) (pure false)
  | succ B1 =>
    cases hc : c (qPrfMsg sk msg) with
    | some v0 =>
      simp only [runFastSignTape, hc]
      exact pull_tape_runFastSignTapeStep1 hp hn row msg v0 B1 c k1 k2 hk
    | none =>
      simp only [runFastSignTape, hc]
      refine (SameDist.bind_comm ($ᵗ Tape) ($ᵗ BitVec 256) _).trans ?_
      exact SameDist.bind_right _ fun v0 =>
        pull_tape_runFastSignTapeStep1 hp hn row msg v0 B1 (c.cacheQuery (qPrfMsg sk msg) v0) k1 k2 hk

attribute [local irreducible] runFastSignTape

/-- Tape-coupled execution of an adversary `oa` interacting with `fastSign hp hn sk`. -/
def runTapeAdv (hp : PubTable) (hn : NodeTable) (sk : SecretKey) (tape : Tape) :
    OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes)) →
    Nat → Nat → QueryCache HashSpec → SigningLog Params.sizes →
    (Option (Forgery Params.sizes) → SigningLog Params.sizes → Nat → QueryCache HashSpec → ProbComp Bool) →
    ProbComp Bool :=
  OracleComp.construct
    (fun final _slot B c log post => post final log B c)
    (fun q _ ih slot B c log post =>
      match q with
      | Sum.inl (Sum.inl u) =>
        (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun r =>
          ih r slot B c log post
      | Sum.inl (Sum.inr h) =>
        match B with
        | 0 => pure false
        | B' + 1 =>
          match c h with
          | some v => ih v slot B' c log post
          | none => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
              ih v slot B' (c.cacheQuery h v) log post
      | Sum.inr msg =>
        let row := if hs : slot < LIFETIME then tape ⟨slot, hs⟩ else defaultTapeRow
        runFastSignTape hp hn sk row msg B c fun res B' c' =>
          ih res (slot + 1) B' c' (log ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)]) post)

/-- Updating a single coordinate `idx` of a uniform `tape : Tape` preserves `$ᵗ Tape`. -/
private theorem sameDist_update_tape (idx : Fin LIFETIME) :
    SameDist
      (($ᵗ Tape : ProbComp Tape) >>= fun tape =>
        ($ᵗ TapeRow : ProbComp TapeRow) >>= fun row =>
          pure (Function.update tape idx row))
      ($ᵗ Tape : ProbComp Tape) :=
  sameDist_update_fun (α := Fin LIFETIME) (β := TapeRow)
    (probOutput_uniformSample Tape) (probOutput_uniformSample TapeRow) idx

private theorem runTapeAdv_pure (hp : PubTable) (hn : NodeTable) (sk : SecretKey) (tape : Tape)
    (r : Option (Forgery Params.sizes)) (slot B : Nat) (c : QueryCache HashSpec)
    (log : SigningLog Params.sizes)
    (post : Option (Forgery Params.sizes) → SigningLog Params.sizes → Nat → QueryCache HashSpec → ProbComp Bool) :
    runTapeAdv hp hn sk tape (pure r) slot B c log post = post r log B c := rfl

private theorem runTapeAdv_unif (hp : PubTable) (hn : NodeTable) (sk : SecretKey) (tape : Tape)
    (u : unifSpec.Domain)
    (cont : unifSpec.Range u → OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes)))
    (slot B : Nat) (c : QueryCache HashSpec) (log : SigningLog Params.sizes)
    (post : Option (Forgery Params.sizes) → SigningLog Params.sizes → Nat → QueryCache HashSpec → ProbComp Bool) :
    runTapeAdv hp hn sk tape (advQuery (Sum.inl (Sum.inl u)) >>= cont) slot B c log post =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun r =>
        runTapeAdv hp hn sk tape (cont r) slot B c log post := rfl

private theorem runTapeAdv_hash (hp : PubTable) (hn : NodeTable) (sk : SecretKey) (tape : Tape)
    (h : HashSpec.Domain)
    (cont : HashSpec.Range h → OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes)))
    (slot B : Nat) (c : QueryCache HashSpec) (log : SigningLog Params.sizes)
    (post : Option (Forgery Params.sizes) → SigningLog Params.sizes → Nat → QueryCache HashSpec → ProbComp Bool) :
    runTapeAdv hp hn sk tape (advQuery (Sum.inl (Sum.inr h)) >>= cont) slot B c log post =
      match B with
      | 0 => pure false
      | B' + 1 =>
        match c h with
        | some v => runTapeAdv hp hn sk tape (cont v) slot B' c log post
        | none => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
            runTapeAdv hp hn sk tape (cont v) slot B' (c.cacheQuery h v) log post := rfl

private theorem runTapeAdv_sign (hp : PubTable) (hn : NodeTable) (sk : SecretKey) (tape : Tape)
    (msg : (SigningSpec Params.sizes).Domain)
    (cont : Option (Bytes Params.sizes.signature) → OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes)))
    (slot B : Nat) (c : QueryCache HashSpec) (log : SigningLog Params.sizes)
    (post : Option (Forgery Params.sizes) → SigningLog Params.sizes → Nat → QueryCache HashSpec → ProbComp Bool) :
    runTapeAdv hp hn sk tape (advQuery (Sum.inr msg) >>= cont) slot B c log post =
      let row := if hs : slot < LIFETIME then tape ⟨slot, hs⟩ else defaultTapeRow
      runFastSignTape hp hn sk row msg B c fun res B' c' =>
        runTapeAdv hp hn sk tape (cont res) (slot + 1) B' c'
          (log ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)]) post := rfl

attribute [local irreducible] runTapeAdv

/-- `runTapeAdv` on `capSign cap oa` only reads `tape` coordinates `≥ slot`. -/
private theorem runTapeAdv_congr_ge (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (t₁ t₂ : Tape) (oa : OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes))) :
    ∀ (cap slot B : Nat) (c : QueryCache HashSpec) (log : SigningLog Params.sizes)
      (post : Option (Forgery Params.sizes) → SigningLog Params.sizes → Nat → QueryCache HashSpec → ProbComp Bool),
      (∀ i : Fin LIFETIME, slot ≤ i.val → t₁ i = t₂ i) →
      runTapeAdv hp hn sk t₁ (capSign cap oa) slot B c log post =
        runTapeAdv hp hn sk t₂ (capSign cap oa) slot B c log post := by
  induction oa using OracleComp.inductionOn with
  | pure r =>
    intro cap slot B c log post _
    have hcap_p : capSign cap (pure r) = pure r := rfl
    rw [hcap_p, runTapeAdv_pure, runTapeAdv_pure]
  | query_bind q cont ih =>
    intro cap slot B c log post hag
    cases q with
    | inl w =>
      have hcap : capSign cap (advQuery (Sum.inl w) >>= cont) =
          advQuery (Sum.inl w) >>= fun r => capSign cap (cont r) := rfl
      change runTapeAdv hp hn sk t₁ (capSign cap (advQuery (Sum.inl w) >>= cont)) slot B c log post =
        runTapeAdv hp hn sk t₂ (capSign cap (advQuery (Sum.inl w) >>= cont)) slot B c log post
      rw [hcap]
      cases w with
      | inl u =>
        rw [runTapeAdv_unif, runTapeAdv_unif]
        exact bind_congr fun r => ih r cap slot B c log post hag
      | inr h =>
        rw [runTapeAdv_hash, runTapeAdv_hash]
        cases B with
        | zero => rfl
        | succ B' =>
          dsimp only
          cases c h with
          | some v => exact ih v cap slot B' c log post hag
          | none => exact bind_congr fun v => ih v cap slot B' (c.cacheQuery h v) log post hag
    | inr msg =>
      cases cap with
      | zero =>
        have hcap_z : capSign 0 (advQuery (Sum.inr msg) >>= cont) = pure none := rfl
        change runTapeAdv hp hn sk t₁ (capSign 0 (advQuery (Sum.inr msg) >>= cont)) slot B c log post =
          runTapeAdv hp hn sk t₂ (capSign 0 (advQuery (Sum.inr msg) >>= cont)) slot B c log post
        rw [hcap_z, runTapeAdv_pure, runTapeAdv_pure]
      | succ cap' =>
        have hcap : capSign (cap' + 1) (advQuery (Sum.inr msg) >>= cont) =
            advQuery (Sum.inr msg) >>= fun r => capSign cap' (cont r) := rfl
        change runTapeAdv hp hn sk t₁ (capSign (cap' + 1) (advQuery (Sum.inr msg) >>= cont)) slot B c log post =
          runTapeAdv hp hn sk t₂ (capSign (cap' + 1) (advQuery (Sum.inr msg) >>= cont)) slot B c log post
        rw [hcap, runTapeAdv_sign, runTapeAdv_sign]
        dsimp only
        have hrow : (if hs : slot < LIFETIME then t₁ ⟨slot, hs⟩ else defaultTapeRow) =
            (if hs : slot < LIFETIME then t₂ ⟨slot, hs⟩ else defaultTapeRow) := by
          split_ifs with hs
          · exact hag ⟨slot, hs⟩ le_rfl
          · rfl
        rw [hrow]
        congr 1; funext res B' c'
        exact ih res cap' (slot + 1) B' c' _ post (fun i hi => hag i (by omega))

private lemma simulateQ_lift_query'' {ι : Type} {spec : OracleSpec ι} {m : Type → Type}
    [Monad m] [LawfulMonad m] (impl : QueryImpl spec m) (q : spec.Domain) :
    simulateQ impl (liftM (OracleSpec.query (spec := spec) q) : OracleComp spec (spec.Range q)) =
      impl q := by
  rw [simulateQ_query]; exact id_map (impl q)

private theorem simulateQ_interact_inl''
    (signFn : Message → OracleComp World (Option (Bytes Params.sizes.signature)))
    (w : World.Domain)
    (cont : World.Range w → OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes))) :
    (simulateQ
      (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
        loggingSignOracle signFn) (advQuery (Sum.inl w) >>= cont)).run =
      worldQuery w >>= fun r =>
        (simulateQ
          (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
            loggingSignOracle signFn) (cont r)).run := by
  unfold advQuery worldQuery
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_lift_query'', QueryImpl.add_apply_inl,
    QueryImpl.ofLift_apply]
  have hlift : (liftM (OracleSpec.query (spec := World) w) :
      WriterT (SigningLog Params.sizes) (OracleComp World) (World.Range w)).run =
      (fun r => (r, ([] : SigningLog Params.sizes))) <$>
        (liftM (OracleSpec.query (spec := World) w) : OracleComp World (World.Range w)) := rfl
  rw [hlift]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind, List.nil_append]
  refine bind_congr fun r => ?_
  have h1 : ∀ {β : Type} (ma : OracleComp World β), (ma >>= pure ∘ fun x => x) = ma := fun ma => by
    change (ma >>= fun x => pure x) = ma; exact bind_pure ma
  exact h1 _

private theorem simulateQ_interact_inr''
    (signFn : Message → OracleComp World (Option (Bytes Params.sizes.signature)))
    (m : Message)
    (cont : Option (Bytes Params.sizes.signature) →
      OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes))) :
    (simulateQ
      (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
        loggingSignOracle signFn) (advQuery (Sum.inr m) >>= cont)).run =
      signFn m >>= fun r =>
        (fun p => (p.1, (⟨m, r⟩ : Sigma (SigningSpec Params.sizes).Range) :: p.2)) <$>
          (simulateQ
            (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
              loggingSignOracle signFn) (cont r)).run := by
  unfold advQuery loggingSignOracle
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_lift_query'', QueryImpl.add_apply_inr,
    QueryImpl.withLogging_apply, WriterT.run_bind]
  have hlift : (WriterT.run (liftM (signFn m) :
      WriterT (SigningLog Params.sizes) (OracleComp World) _)) =
      (fun r => (r, ([] : SigningLog Params.sizes))) <$> signFn m := rfl
  change ((WriterT.run (liftM (signFn m) :
      WriterT (SigningLog Params.sizes) (OracleComp World) _) >>= _) >>= _) = _
  rw [hlift]
  simp only [WriterT.run_bind, WriterT.run_tell, WriterT.run_pure, map_eq_bind_pure_comp,
    bind_assoc, Function.comp_apply, pure_bind, List.nil_append, List.singleton_append]
  refine bind_congr fun r => ?_
  change _ >>= (fun x : Option (Forgery Params.sizes) × SigningLog Params.sizes =>
    pure (x.1, (⟨m, r⟩ : Sigma (SigningSpec Params.sizes).Range) :: ([] ++ x.2))) = _
  simp only [List.nil_append]; rfl

/-- Exact `SameDist` equivalence between `runTapeAdv` (averaged over `tape ← $ᵗ Tape`) and
`runWorld c (cutWorld B (sim_fastSign (capSign cap oa) >>= post))` whenever `slot + cap ≤ LIFETIME`. -/
theorem runTapeAdv_sameDist (hp : PubTable) (hn : NodeTable) (sk : SecretKey)
    (oa : OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes))) :
    ∀ (cap slot B : Nat), slot + cap ≤ LIFETIME → ∀ (c : QueryCache HashSpec)
      (prefixLog : SigningLog Params.sizes)
      (post : Option (Forgery Params.sizes) → SigningLog Params.sizes → OracleComp World Bool),
      SameDist
        (($ᵗ Tape : ProbComp Tape) >>= fun tape =>
          runTapeAdv hp hn sk tape (capSign cap oa) slot B c prefixLog
            (fun final log B' c' => runWorld c' (cutWorld B' (post final log))))
        (runWorld c (cutWorld B (do
          let (final, log) ← (simulateQ
            (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
              loggingSignOracle (fun m => liftM (fastSign hp hn sk m)))
            (capSign cap oa)).run
          post final (prefixLog ++ log)))) := by
  induction oa using OracleComp.inductionOn with
  | pure r =>
    intro cap slot B _ c prefixLog post
    have hcap_p : capSign cap (pure r) = pure r := rfl
    rw [hcap_p]
    simp_rw [runTapeAdv_pure]
    have hrhs : (do
        let (final, log) ← (simulateQ
          (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
            loggingSignOracle (fun m => liftM (fastSign hp hn sk m))) (pure r)).run
        post final (prefixLog ++ log)) = post r prefixLog := by
      simp
    rw [hrhs]
    exact SameDist.bind_const ($ᵗ Tape) _
  | query_bind q cont ih =>
    intro cap slot B hcap c prefixLog post
    cases q with
    | inl w =>
      have hcap_inl : capSign cap (advQuery (Sum.inl w) >>= cont) =
          advQuery (Sum.inl w) >>= fun r => capSign cap (cont r) := rfl
      have hrhs : (do
          let (final, log) ← (simulateQ
            (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
              loggingSignOracle (fun m => liftM (fastSign hp hn sk m)))
            (capSign cap (advQuery (Sum.inl w) >>= cont))).run
          post final (prefixLog ++ log)) =
          worldQuery w >>= fun r => (do
            let (final, log) ← (simulateQ
              (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
                loggingSignOracle (fun m => liftM (fastSign hp hn sk m)))
              (capSign cap (cont r))).run
            post final (prefixLog ++ log)) := by
        rw [hcap_inl, simulateQ_interact_inl'', bind_assoc]
      change SameDist
        (($ᵗ Tape : ProbComp Tape) >>= fun tape =>
          runTapeAdv hp hn sk tape (capSign cap (advQuery (Sum.inl w) >>= cont)) slot B c prefixLog
            (fun final log B' c' => runWorld c' (cutWorld B' (post final log))))
        (runWorld c (cutWorld B (do
          let (final, log) ← (simulateQ
            (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
              loggingSignOracle (fun m => liftM (fastSign hp hn sk m)))
            (capSign cap (advQuery (Sum.inl w) >>= cont))).run
          post final (prefixLog ++ log))))
      rw [hrhs, hcap_inl]
      cases w with
      | inl u =>
        rw [cutWorld_query_inl, runWorld_query_inl]
        simp_rw [runTapeAdv_unif]
        refine (SameDist.bind_comm ($ᵗ Tape) _ _).trans ?_
        exact SameDist.bind_right _ fun r => ih r cap slot B hcap c prefixLog post
      | inr h =>
        simp_rw [runTapeAdv_hash]
        cases B with
        | zero =>
          rw [cutWorld_query_inr_zero, runWorld_pure]
          exact SameDist.bind_const ($ᵗ Tape) _
        | succ B' =>
          rw [cutWorld_query_inr_succ, runWorld_query_inr]
          cases hc : c h with
          | some v =>
            dsimp only
            exact ih v cap slot B' hcap c prefixLog post
          | none =>
            dsimp only
            refine (SameDist.bind_comm ($ᵗ Tape) ($ᵗ BitVec 256) _).trans ?_
            exact SameDist.bind_right _ fun v => ih v cap slot B' hcap (c.cacheQuery h v) prefixLog post
    | inr msg =>
      cases cap with
      | zero =>
        have hcap_z : capSign 0 (advQuery (Sum.inr msg) >>= cont) = pure none := rfl
        change SameDist
          (($ᵗ Tape : ProbComp Tape) >>= fun tape =>
            runTapeAdv hp hn sk tape (capSign 0 (advQuery (Sum.inr msg) >>= cont)) slot B c prefixLog
              (fun final log B' c' => runWorld c' (cutWorld B' (post final log))))
          (runWorld c (cutWorld B (do
            let (final, log) ← (simulateQ
              (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
                loggingSignOracle (fun m => liftM (fastSign hp hn sk m)))
              (capSign 0 (advQuery (Sum.inr msg) >>= cont))).run
            post final (prefixLog ++ log))))
        rw [hcap_z]
        simp_rw [runTapeAdv_pure]
        have hrhs : (do
            let (final, log) ← (simulateQ
              (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
                loggingSignOracle (fun m => liftM (fastSign hp hn sk m))) (pure none)).run
            post final (prefixLog ++ log)) = post none prefixLog := by simp
        rw [hrhs]
        exact SameDist.bind_const ($ᵗ Tape) _
      | succ cap' =>
        have hsl : slot < LIFETIME := by omega
        have hcap_inr : capSign (cap' + 1) (advQuery (Sum.inr msg) >>= cont) =
            advQuery (Sum.inr msg) >>= fun r => capSign cap' (cont r) := rfl
        have hrhs : (do
            let (final, log) ← (simulateQ
              (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
                loggingSignOracle (fun m => liftM (fastSign hp hn sk m)))
              (capSign (cap' + 1) (advQuery (Sum.inr msg) >>= cont))).run
            post final (prefixLog ++ log)) =
            liftM (fastSign hp hn sk msg) >>= fun res => (do
              let (final, log) ← (simulateQ
                (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
                  loggingSignOracle (fun m => liftM (fastSign hp hn sk m)))
                (capSign cap' (cont res))).run
              post final ((prefixLog ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)]) ++ log)) := by
          rw [hcap_inr, simulateQ_interact_inr'', bind_assoc]
          refine bind_congr fun res => ?_
          simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
          refine bind_congr fun p => ?_
          simp
        change SameDist
          (($ᵗ Tape : ProbComp Tape) >>= fun tape =>
            runTapeAdv hp hn sk tape (capSign (cap' + 1) (advQuery (Sum.inr msg) >>= cont)) slot B c prefixLog
              (fun final log B' c' => runWorld c' (cutWorld B' (post final log))))
          (runWorld c (cutWorld B (do
            let (final, log) ← (simulateQ
              (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
                loggingSignOracle (fun m => liftM (fastSign hp hn sk m)))
              (capSign (cap' + 1) (advQuery (Sum.inr msg) >>= cont))).run
            post final (prefixLog ++ log))))
        rw [hrhs, hcap_inr]
        simp_rw [runTapeAdv_sign]
        -- Re-sample `tape ⟨slot, hsl⟩` freshly as `row ← $ᵗ TapeRow`, pull `tape` inside via `SameDist.bind_comm`,
        -- apply `ih` to the continuation, then apply `runFastSignTape_sameDist`!
        let contW : Option (Bytes Params.sizes.signature) → OracleComp World Bool := fun res => do
          let (final, log) ← (simulateQ
            (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
              loggingSignOracle (fun m => liftM (fastSign hp hn sk m)))
            (capSign cap' (cont res))).run
          post final ((prefixLog ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)]) ++ log)
        have hstep_lhs :
            SameDist
              (($ᵗ Tape : ProbComp Tape) >>= fun tape =>
                runFastSignTape hp hn sk (if hs : slot < LIFETIME then tape ⟨slot, hs⟩ else defaultTapeRow) msg B c
                  (fun res B' c' => runTapeAdv hp hn sk tape (capSign cap' (cont res)) (slot + 1) B' c'
                    (prefixLog ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)])
                    (fun final log B'' c'' => runWorld c'' (cutWorld B'' (post final log)))))
              (($ᵗ TapeRow : ProbComp TapeRow) >>= fun row =>
                runFastSignTape hp hn sk row msg B c (fun res B' c' => runWorld c' (cutWorld B' (contW res)))) := by
          refine ((sameDist_update_tape ⟨slot, hsl⟩).symm.bind_left _).trans ?_
          simp only [bind_assoc, pure_bind, hsl, ↓reduceDIte, Function.update_self]
          refine (SameDist.bind_comm ($ᵗ Tape) ($ᵗ TapeRow) _).trans ?_
          refine SameDist.bind_right ($ᵗ TapeRow) fun row => ?_
          have hcongr_tail : ∀ (tape : Tape) (res : Option (Bytes Params.sizes.signature))
              (B' : Nat) (c' : QueryCache HashSpec),
              runTapeAdv hp hn sk (Function.update tape ⟨slot, hsl⟩ row) (capSign cap' (cont res))
                  (slot + 1) B' c' (prefixLog ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)])
                  (fun final log B'' c'' => runWorld c'' (cutWorld B'' (post final log))) =
                runTapeAdv hp hn sk tape (capSign cap' (cont res))
                  (slot + 1) B' c' (prefixLog ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)])
                  (fun final log B'' c'' => runWorld c'' (cutWorld B'' (post final log))) := by
            intro tape res B' c'
            refine runTapeAdv_congr_ge hp hn sk _ tape (cont res) cap' (slot + 1) B' c' _ _ ?_
            intro i hi
            have hne : i ≠ ⟨slot, hsl⟩ := fun h => by rw [h] at hi; simp at hi
            simp [hne]
          simp_rw [hcongr_tail]
          exact pull_tape_runFastSignTape hp hn sk row msg B c _ _ fun res B' c' =>
            ih res cap' (slot + 1) B' (by omega) c'
              (prefixLog ++ [(⟨msg, res⟩ : Sigma (SigningSpec Params.sizes).Range)]) post
        exact hstep_lhs.trans (runFastSignTape_sameDist hp hn sk msg B c contW)

/-- **Combined Pre-Planting + Post-Winner Dom-5 Erasure + Tape-Coupling Reduction:**
For every `adversary` and `2 ≤ Q`:
`Pr[won ∧ calls ≤ Q | specSecurityExperiment adversary]` is bounded by running `runTapeAdv`
starting from `honCacheCore hp hn sk` with `(sk, hp, hn, tape)` sampled independently uniformly. -/
theorem prob_specSecurityExperiment_le_tape (adversary : Adversary Params.sizes)
    (Q : Nat) (hQ : 2 ≤ Q) :
    Pr[fun (won, calls) => won = true ∧ calls ≤ Q | specSecurityExperiment adversary] ≤
      Pr[= true | (do
        let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
        let hp ← ($ᵗ PubTable : ProbComp PubTable)
        let hn ← ($ᵗ NodeTable : ProbComp NodeTable)
        let tape ← ($ᵗ Tape : ProbComp Tape)
        runTapeAdv hp hn sk tape (capSign LIFETIME (adversary (pubPk hp))) 0 (Q - 2)
          (honCacheCore hp hn sk) [] (fun final log B c =>
            match final with
            | none => pure false
            | some forgery =>
              runWorld c (cutWorld B (do
                let forged ← liftM (specCheckForgery (pubPk hp) log forgery)
                return decide log.WithinLifetime && forged))))] := by
  refine le_trans (prob_specSecurityExperiment_le_fastSign adversary Q hQ) ?_
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun sk => mul_le_mul_right ?_ _
  -- Commute `hp` and `hn` so we can apply `sameDist_honCache_eq_core`!
  let postW : PubTable → Option (Forgery Params.sizes) → SigningLog Params.sizes → OracleComp World Bool :=
    fun hp final log =>
      match final with
      | none => pure false
      | some forgery => do
        let forged ← liftM (specCheckForgery (pubPk hp) log forgery)
        return decide log.WithinLifetime && forged
  let body : PubTable → NodeTable → OracleComp World Bool := fun hp hn =>
    cutWorld (Q - 2) (do
      let (final, log) ← (simulateQ
        (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
          loggingSignOracle (fun msg => liftM (fastSign hp hn sk msg)))
        (capSign LIFETIME (adversary (pubPk hp)))).run
      postW hp final log)
  have hcomm := SameDist.bind_comm ($ᵗ PubTable : ProbComp PubTable) ($ᵗ NodeTable : ProbComp NodeTable)
    (fun hp hn => runWorld (honCache hp hn sk) (body hp hn)) true
  refine le_trans (le_of_eq (b := Pr[= true | ($ᵗ PubTable : ProbComp PubTable) >>= fun hp =>
      ($ᵗ NodeTable : ProbComp NodeTable) >>= fun hn => runWorld (honCache hp hn sk) (body hp hn)]) ?_) ?_
  · refine congrArg (fun p => Pr[= true | p]) ?_
    refine bind_congr fun hp => bind_congr fun hn => ?_
    dsimp only [body, postW]
    exact congrArg (runWorld (honCache hp hn sk))
      (congrArg (cutWorld (Q - 2)) (bind_congr fun p => by cases p.1 <;> rfl))
  rw [hcomm]
  have hcore : SameDist
      (($ᵗ NodeTable : ProbComp NodeTable) >>= fun hn =>
        ($ᵗ PubTable : ProbComp PubTable) >>= fun hp => runWorld (honCache hp hn sk) (body hp hn))
      (($ᵗ NodeTable : ProbComp NodeTable) >>= fun hn =>
        ($ᵗ PubTable : ProbComp PubTable) >>= fun hp => runWorld (honCacheCore hp hn sk) (body hp hn)) := by
    refine SameDist.bind_right _ fun hn => sameDist_honCache_eq_core hn sk (fun hp => body hp hn) ?_
    intro hp post
    dsimp only [body, postW]
    rw [pubPk_patchPostDom5]
    have hfs : (fun msg => (liftM (fastSign (patchPostDom5 hp post) hn sk msg) : OracleComp World _)) =
        (fun msg => (liftM (fastSign hp hn sk msg) : OracleComp World _)) :=
      funext fun msg => congrArg liftM (fastSign_patchPostDom5 hp post hn sk msg)
    rw [hfs]
  rw [hcore true]
  have hcomm2 := SameDist.bind_comm ($ᵗ NodeTable : ProbComp NodeTable) ($ᵗ PubTable : ProbComp PubTable)
    (fun hn hp => runWorld (honCacheCore hp hn sk) (body hp hn)) true
  rw [hcomm2]
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun hp => mul_le_mul_right ?_ _
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun hn => mul_le_mul_right ?_ _
  have htape := (runTapeAdv_sameDist hp hn sk (adversary (pubPk hp)) LIFETIME 0 (Q - 2)
    (by simp) (honCacheCore hp hn sk) [] (postW hp)) true
  simp only [List.nil_append] at htape
  have hpost_eq : (fun final log B' c' => runWorld c' (cutWorld B' (postW hp final log))) =
      (fun final log B' c' => match final with
        | none => pure false
        | some forgery => runWorld c' (cutWorld B' (do
          let forged ← liftM (specCheckForgery (pubPk hp) log forgery)
          return decide log.WithinLifetime && forged))) := by
    funext final log B' c'; cases final <;> simp only [postW, cutWorld_pure, runWorld_pure]
  rw [hpost_eq] at htape
  exact le_of_eq htape.symm

/-! ### 3. Query Payload Extractors & `verifySpec_queryAddr_inBounds` -/

/-- Extract the 128-bit `sk_prf` candidate embedded in any Domain 0, 1, or 2 query. -/
def extractSkPrf (q : Query) : Option Node :=
  let d := queryDomain q
  if d = 0 then some (mkNode (queryWord q 2) (queryWord q 3))
  else if d = 1 ∨ d = 2 then some (mkNode (queryWord q 4) (queryWord q 5))
  else none

private theorem mkNode_word23_eq_hi (sk : SecretKey) :
    mkNode (wordOf256 sk 2) (wordOf256 sk 3) = hashHiNode sk := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [mkNode, wordOf256, hashHiNode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h64 : i < 64
  · simp [h64, hi]
  · have hlt : i - 64 < 64 := by omega
    have hadd1 : 64 * 3 + (i - 64) = 128 + i := by omega
    simp [h64, hlt, hadd1, hi]

theorem extractSkPrf_qPrfMsg (sk : SecretKey) (msg : Message) :
    extractSkPrf (qPrfMsg sk msg) = some (hashHiNode sk) := by
  unfold extractSkPrf
  rw [queryDomain_qPrfMsg, if_pos rfl]
  have h2 : queryWord (qPrfMsg sk msg) 2 = wordOf256 sk 2 := by
    unfold qPrfMsg query1; exact queryWord_queryOfWords (k := 0) _ ⟨2, by decide⟩
  have h3 : queryWord (qPrfMsg sk msg) 3 = wordOf256 sk 3 := by
    unfold qPrfMsg query1; exact queryWord_queryOfWords (k := 0) _ ⟨3, by decide⟩
  rw [h2, h3, mkNode_word23_eq_hi]

theorem extractSkPrf_qPrfFors (tree0 leaf0 t p : Nat) (sk : SecretKey) :
    extractSkPrf (qPrfFors tree0 leaf0 t p sk) = some (hashHiNode sk) := by
  unfold extractSkPrf
  rw [queryDomain_qPrfFors, if_neg (by decide), if_pos (Or.inl rfl)]
  have h4 : queryWord (qPrfFors tree0 leaf0 t p sk) 4 = wordOf256 sk 2 := by
    unfold qPrfFors query1; exact queryWord_queryOfWords (k := 0) _ ⟨4, by decide⟩
  have h5 : queryWord (qPrfFors tree0 leaf0 t p sk) 5 = wordOf256 sk 3 := by
    unfold qPrfFors query1; exact queryWord_queryOfWords (k := 0) _ ⟨5, by decide⟩
  rw [h4, h5, mkNode_word23_eq_hi]

theorem extractSkPrf_qPrfWots (l tree leaf p : Nat) (sk : SecretKey) :
    extractSkPrf (qPrfWots l tree leaf p sk) = some (hashHiNode sk) := by
  unfold extractSkPrf
  rw [queryDomain_qPrfWots, if_neg (by decide), if_pos (Or.inr rfl)]
  have h4 : queryWord (qPrfWots l tree leaf p sk) 4 = wordOf256 sk 2 := by
    unfold qPrfWots query1; exact queryWord_queryOfWords (k := 0) _ ⟨4, by decide⟩
  have h5 : queryWord (qPrfWots l tree leaf p sk) 5 = wordOf256 sk 3 := by
    unfold qPrfWots query1; exact queryWord_queryOfWords (k := 0) _ ⟨5, by decide⟩
  rw [h4, h5, mkNode_word23_eq_hi]

/-- Extract `(mHash, r)` from a Domain-4 query `qMsgDigest gCtr r mHash`. -/
def extractDom4 (q : Query) : BitVec 256 × Node :=
  let r := mkNode (queryWord q 2) (queryWord q 3)
  let mLo := mkNode (queryWord q 4) (queryWord q 5)
  let mHi := mkNode (queryWord q 6) (queryWord q 7)
  (mHi ++ mLo, r)

theorem extractDom4_qMsgDigest (gCtr : Nat) (r : Node) (mHash : BitVec 256) :
    extractDom4 (qMsgDigest gCtr r mHash) = (mHash, r) := by
  unfold extractDom4
  have h2 : queryWord (qMsgDigest gCtr r mHash) 2 = nodeLo r := by
    unfold qMsgDigest query1; exact queryWord_queryOfWords (k := 0) _ ⟨2, by decide⟩
  have h3 : queryWord (qMsgDigest gCtr r mHash) 3 = nodeHi r := by
    unfold qMsgDigest query1; exact queryWord_queryOfWords (k := 0) _ ⟨3, by decide⟩
  have h4 : queryWord (qMsgDigest gCtr r mHash) 4 = wordOf256 mHash 0 := by
    unfold qMsgDigest query1; exact queryWord_queryOfWords (k := 0) _ ⟨4, by decide⟩
  have h5 : queryWord (qMsgDigest gCtr r mHash) 5 = wordOf256 mHash 1 := by
    unfold qMsgDigest query1; exact queryWord_queryOfWords (k := 0) _ ⟨5, by decide⟩
  have h6 : queryWord (qMsgDigest gCtr r mHash) 6 = wordOf256 mHash 2 := by
    unfold qMsgDigest query1; exact queryWord_queryOfWords (k := 0) _ ⟨6, by decide⟩
  have h7 : queryWord (qMsgDigest gCtr r mHash) 7 = wordOf256 mHash 3 := by
    unfold qMsgDigest query1; exact queryWord_queryOfWords (k := 0) _ ⟨7, by decide⟩
  rw [h2, h3, h4, h5, h6, h7, mkNode_eta]
  refine Prod.ext ?_ rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [mkNode, wordOf256, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h128 : i < 128
  · simp only [h128, ↓reduceIte]
    by_cases h64 : i < 64
    · simp [h64]
    · have hlt : i - 64 < 64 := by omega
      have hadd : 64 * 1 + (i - 64) = i := by omega
      simp [h64, hlt, hadd]
  · simp only [h128, ↓reduceIte]
    by_cases h192 : i - 128 < 64
    · have hadd : 64 * 2 + (i - 128) = i := by omega
      simp [h192, hadd]
    · have hlt : i - 128 - 64 < 64 := by omega
      have hadd : 64 * 3 + (i - 128 - 64) = i := by omega
      simp [h192, hlt, hadd]

/-- Extract the 128-bit payload node at words 2–3 (used by Domains 6 and 9). -/
def extractNode23 (q : Query) : Node :=
  mkNode (queryWord q 2) (queryWord q 3)

theorem extractNode23_qForsLeaf (tree0 leaf0 t idx : Nat) (x : Node) :
    extractNode23 (qForsLeaf tree0 leaf0 t idx x) = x := by
  unfold extractNode23
  have h2 : queryWord (qForsLeaf tree0 leaf0 t idx x) 2 = nodeLo x := by
    unfold qForsLeaf query1; exact queryWord_queryOfWords (k := 0) _ ⟨2, by decide⟩
  have h3 : queryWord (qForsLeaf tree0 leaf0 t idx x) 3 = nodeHi x := by
    unfold qForsLeaf query1; exact queryWord_queryOfWords (k := 0) _ ⟨3, by decide⟩
  rw [h2, h3, mkNode_eta]

theorem extractNode23_qWotsChain (l tree leaf chain step : Nat) (x : Node) :
    extractNode23 (qWotsChain l tree leaf chain step x) = x := by
  unfold extractNode23
  have h2 : queryWord (qWotsChain l tree leaf chain step x) 2 = nodeLo x := by
    unfold qWotsChain query1; exact queryWord_queryOfWords (k := 0) _ ⟨2, by decide⟩
  have h3 : queryWord (qWotsChain l tree leaf chain step x) 3 = nodeHi x := by
    unfold qWotsChain query1; exact queryWord_queryOfWords (k := 0) _ ⟨3, by decide⟩
  rw [h2, h3, mkNode_eta]

/-- A `TreeAddr` is in-bounds iff it corresponds to a valid address inside the `2^44` hypertree. -/
def TreeAddrInBounds : TreeAddr → Prop
  | .dom5 l tree leaf =>
      l < HT_LAYERS ∧ tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l) ∧ leaf < 2 ^ layerHp l
  | .dom6 tree0 leaf0 t idx =>
      tree0 < 2 ^ (HT_HEIGHT - 9) ∧ leaf0 < 512 ∧ t < FORS_TREES ∧ idx < 2 ^ FORS_HEIGHT
  | .dom7 tree0 leaf0 t h idx =>
      tree0 < 2 ^ (HT_HEIGHT - 9) ∧ leaf0 < 512 ∧ t < FORS_TREES ∧
        1 ≤ h ∧ h ≤ FORS_HEIGHT ∧ idx < 2 ^ (FORS_HEIGHT - h)
  | .dom8 tree0 leaf0 =>
      tree0 < 2 ^ (HT_HEIGHT - 9) ∧ leaf0 < 512
  | .dom9 l tree leaf chain step =>
      l < HT_LAYERS ∧ tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l) ∧ leaf < 2 ^ layerHp l ∧
        chain < WOTS_LEN ∧ step < wotsMaxDigit chain
  | .dom10 l tree leaf =>
      l < HT_LAYERS ∧ tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l) ∧ leaf < 2 ^ layerHp l
  | .dom11 l tree h idx =>
      l < HT_LAYERS ∧ tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l) ∧
        1 ≤ h ∧ h ≤ layerHp l ∧ idx < 2 ^ (layerHp l - h)

theorem layerTree_lt_bound (pos l : Nat) (hpos : pos < 2 ^ HT_HEIGHT) (hl : l < HT_LAYERS) :
    layerTree pos l < 2 ^ (HT_HEIGHT - layerShift l - layerHp l) := by
  unfold HT_LAYERS at hl
  interval_cases l
  · unfold layerTree layerShift layerHp
    simp only [show (0 : Nat) < 4 by decide, ↓reduceIte, Nat.zero_add, Nat.mul_one, Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    have h43 : 2 ^ 9 * 2 ^ (HT_HEIGHT - 9 * 0 - 9) = 2 ^ HT_HEIGHT := by decide
    simpa [Nat.mul_comm] using (h43.symm ▸ hpos)
  · unfold layerTree layerShift layerHp
    simp only [show (1 : Nat) < 4 by decide, ↓reduceIte, Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    have h43 : 2 ^ (9 * (1 + 1)) * 2 ^ (HT_HEIGHT - 9 * 1 - 9) = 2 ^ HT_HEIGHT := by decide
    simpa [Nat.mul_comm] using (h43.symm ▸ hpos)
  · unfold layerTree layerShift layerHp
    simp only [show (2 : Nat) < 4 by decide, ↓reduceIte, Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    have h43 : 2 ^ (9 * (2 + 1)) * 2 ^ (HT_HEIGHT - 9 * 2 - 9) = 2 ^ HT_HEIGHT := by decide
    simpa [Nat.mul_comm] using (h43.symm ▸ hpos)
  · unfold layerTree layerShift layerHp
    simp only [show (3 : Nat) < 4 by decide, ↓reduceIte, Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    have h43 : 2 ^ (9 * (3 + 1)) * 2 ^ (HT_HEIGHT - 9 * 3 - 9) = 2 ^ HT_HEIGHT := by decide
    simpa [Nat.mul_comm] using (h43.symm ▸ hpos)
  · unfold layerTree layerShift layerHp
    simp only [show ¬ (4 : Nat) < 4 by decide, ↓reduceIte]; decide

attribute [local irreducible] verifyForsLoop verifyHtLoop verifyWotsLoop merkleClimb wotsChain

private theorem verifyForsLoop_queryAddr_inBounds (hash : Hash) (dig : BitVec 256)
    (tree0 leaf0 : Nat) (htr0 : tree0 < 2 ^ (HT_HEIGHT - 9)) (hlf0 : leaf0 < 512) (sig : Sig)
    (q : Query) (a : TreeAddr) (ha : queryAddr q = some a) :
    ∀ (rem t : Nat) (roots : Fin FORS_TREES → Node), t + rem = FORS_TREES →
      q ∈ queryTrace hash (verifyForsLoop dig tree0 leaf0 sig rem t roots) →
      TreeAddrInBounds a := by
  have htr0_64 : tree0 < 2 ^ 64 :=
    lt_of_lt_of_le htr0 (Nat.pow_le_pow_right (by decide) (by decide))
  intro rem
  induction rem with
  | zero => intro t roots _ h; rw [verifyForsLoop.eq_1, queryTrace_pure] at h; cases h
  | succ rem ih =>
    intro t roots hsum h
    have ht : t < FORS_TREES := by omega
    rw [verifyForsLoop.eq_2, dif_pos ht, queryTrace_bind, queryTrace_hashNode,
      Finset.mem_union, Finset.mem_singleton] at h
    rcases h with rfl | h1
    · have hidx := digestForsIdx_lt dig t
      have hidx32 : digestForsIdx dig t < 2 ^ 32 := lt_of_lt_of_le hidx (by decide)
      rw [queryAddr_qForsLeaf htr0_64 hlf0 ht hidx32] at ha; cases ha
      exact ⟨htr0, hlf0, ht, hidx⟩
    · rw [queryTrace_bind, Finset.mem_union] at h1
      rcases h1 with hclimb | hrest
      · have hcl : ∀ (crem ch : Nat) (cur : Node) (cidx : Nat) (auth : Fin crem → Node),
            ch + crem = FORS_HEIGHT → cidx < 2 ^ (FORS_HEIGHT - ch) →
            q ∈ queryTrace hash (merkleClimb (qForsNode tree0 leaf0 t) crem ch cur cidx auth) →
            TreeAddrInBounds a := by
          intro crem
          induction crem with
          | zero => intro ch cur cidx auth _ _ hm; rw [merkleClimb.eq_1, queryTrace_pure] at hm; cases hm
          | succ crem ihc =>
            intro ch cur cidx auth hcs hcidx hm
            rw [merkleClimb.eq_2, queryTrace_bind, queryTrace_hashNode, Finset.mem_union,
              Finset.mem_singleton] at hm
            rcases hm with rfl | hm2
            · have hdiv : cidx / 2 < 2 ^ (FORS_HEIGHT - (ch + 1)) := by
                apply Nat.div_lt_of_lt_mul
                have hexp : (FORS_HEIGHT - (ch + 1)).succ = FORS_HEIGHT - ch := by omega
                rw [← Nat.pow_succ', hexp]; exact hcidx
              have hdiv32 : cidx / 2 < 2 ^ 32 :=
                lt_of_lt_of_le hdiv (Nat.pow_le_pow_right (by decide) (by dsimp [FORS_HEIGHT]; omega))
              have hsh : cidx >>> 1 = cidx / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
              rw [hsh] at ha
              have haddr : queryAddr (qForsNode tree0 leaf0 t (ch + 1) (cidx / 2)
                  (if cidx % 2 = 0 then (cur, auth ⟨0, Nat.succ_pos _⟩) else (auth ⟨0, Nat.succ_pos _⟩, cur)).1
                  (if cidx % 2 = 0 then (cur, auth ⟨0, Nat.succ_pos _⟩) else (auth ⟨0, Nat.succ_pos _⟩, cur)).2) =
                  some (.dom7 tree0 leaf0 t (ch + 1) (cidx / 2)) :=
                queryAddr_qForsNode htr0_64 hlf0 ht (by dsimp [FORS_HEIGHT] at *; omega) hdiv32
              rw [haddr] at ha; cases ha
              exact ⟨htr0, hlf0, ht, by omega, by omega, hdiv⟩
            · have hdiv : cidx / 2 < 2 ^ (FORS_HEIGHT - (ch + 1)) := by
                apply Nat.div_lt_of_lt_mul
                have hexp : (FORS_HEIGHT - (ch + 1)).succ = FORS_HEIGHT - ch := by omega
                rw [← Nat.pow_succ', hexp]; exact hcidx
              have hsh : cidx >>> 1 = cidx / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
              rw [hsh] at hm2
              exact ihc (ch + 1) _ (cidx / 2) _ (by omega) hdiv hm2
        exact hcl FORS_HEIGHT 0 _ (digestForsIdx dig t) _ (Nat.zero_add _)
          (by rw [Nat.sub_zero]; exact digestForsIdx_lt dig t) hclimb
      · exact ih (t + 1) _ (by omega) hrest

private theorem verifyWotsLoop_queryAddr_inBounds (hash : Hash) (sig : Sig)
    (l : Nat) (hl : l < HT_LAYERS) (tree leaf : Nat)
    (htr : tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l)) (hlf : leaf < 2 ^ layerHp l)
    (d : Node) (q : Query) (a : TreeAddr) (ha : queryAddr q = some a) :
    ∀ (wrem j : Nat) (ends : Fin WOTS_LEN → Node), j + wrem = WOTS_LEN →
      q ∈ queryTrace hash (verifyWotsLoop sig l hl tree leaf d wrem j ends) →
      TreeAddrInBounds a := by
  have hl256 : l < 256 := by dsimp [HT_LAYERS] at hl; omega
  have htr64 : tree < 2 ^ 64 :=
    lt_of_lt_of_le htr (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega))
  have hlf65 : leaf < 65536 :=
    lt_of_lt_of_le hlf (le_trans (Nat.pow_le_pow_right (by decide)
      (by unfold layerHp; split_ifs <;> decide : layerHp l ≤ 9)) (by decide))
  intro wrem
  induction wrem with
  | zero => intro j ends _ hw; rw [verifyWotsLoop.eq_1, queryTrace_pure] at hw; cases hw
  | succ wrem ihw =>
    intro j ends hwsum hw
    have hj : j < WOTS_LEN := by omega
    have hj24 : j < 2 ^ 24 := by dsimp [WOTS_LEN] at hj; omega
    rw [verifyWotsLoop.eq_2, dif_pos hj, queryTrace_bind, Finset.mem_union] at hw
    rcases hw with hch | hrest
    · have hch_ib : ∀ (steps start : Nat) (x : Node),
          start + steps ≤ wotsMaxDigit j →
          q ∈ queryTrace hash (wotsChain l tree leaf j start steps x) →
          TreeAddrInBounds a := by
        intro steps
        induction steps with
        | zero => intro start x _ hc; rw [wotsChain.eq_1, queryTrace_pure] at hc; cases hc
        | succ steps ihs =>
          intro start x hle hc
          rw [wotsChain.eq_2, queryTrace_bind, queryTrace_hashNode,
            Finset.mem_union, Finset.mem_singleton] at hc
          rcases hc with rfl | hc2
          · have hst256 : start < 256 := by
              have hm : wotsMaxDigit j ≤ 127 := by unfold wotsMaxDigit; split_ifs <;> decide
              omega
            rw [queryAddr_qWotsChain hl256 htr64 hlf65 hj24 hst256] at ha; cases ha
            exact ⟨hl, htr, hlf, hj, by omega⟩
          · exact ihs (start + 1) _ (by omega) hc2
      have hdle := wotsDigit_le d j
      exact hch_ib _ _ _ (by omega) hch
    · exact ihw (j + 1) _ (by omega) hrest

private theorem merkleClimb_xmss_queryAddr_inBounds (hash : Hash)
    (l : Nat) (hl : l < HT_LAYERS) (tree : Nat)
    (htr : tree < 2 ^ (HT_HEIGHT - layerShift l - layerHp l))
    (q : Query) (a : TreeAddr) (ha : queryAddr q = some a) :
    ∀ (crem ch : Nat) (curN : Node) (cidx : Nat) (auth : Fin crem → Node),
      ch + crem = layerHp l → cidx < 2 ^ (layerHp l - ch) →
      q ∈ queryTrace hash (merkleClimb (qXmssNode l tree) crem ch curN cidx auth) →
      TreeAddrInBounds a := by
  have hl256 : l < 256 := by dsimp [HT_LAYERS] at hl; omega
  have htr64 : tree < 2 ^ 64 :=
    lt_of_lt_of_le htr (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega))
  intro crem
  induction crem with
  | zero => intro ch curN cidx auth _ _ hm; rw [merkleClimb.eq_1, queryTrace_pure] at hm; cases hm
  | succ crem ihc =>
    intro ch curN cidx auth hcs hcidx hm
    rw [merkleClimb.eq_2, queryTrace_bind, queryTrace_hashNode, Finset.mem_union,
      Finset.mem_singleton] at hm
    rcases hm with rfl | hm2
    · have hdiv : cidx / 2 < 2 ^ (layerHp l - (ch + 1)) := by
        apply Nat.div_lt_of_lt_mul
        have hexp : (layerHp l - (ch + 1)).succ = layerHp l - ch := by omega
        rw [← Nat.pow_succ', hexp]; exact hcidx
      have hle9 : layerHp l ≤ 9 := by unfold layerHp; split_ifs <;> decide
      have hdiv32 : cidx / 2 < 2 ^ 32 :=
        lt_of_lt_of_le hdiv (Nat.pow_le_pow_right (by decide) (by omega))
      have hsh : cidx >>> 1 = cidx / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      rw [hsh] at ha
      have haddr : queryAddr (qXmssNode l tree (ch + 1) (cidx / 2)
          (if cidx % 2 = 0 then (curN, auth ⟨0, Nat.succ_pos _⟩) else (auth ⟨0, Nat.succ_pos _⟩, curN)).1
          (if cidx % 2 = 0 then (curN, auth ⟨0, Nat.succ_pos _⟩) else (auth ⟨0, Nat.succ_pos _⟩, curN)).2) =
          some (.dom11 l tree (ch + 1) (cidx / 2)) :=
        queryAddr_qXmssNode hl256 htr64 (by omega) hdiv32
      rw [haddr] at ha; cases ha
      exact ⟨hl, htr, by omega, by omega, hdiv⟩
    · have hdiv : cidx / 2 < 2 ^ (layerHp l - (ch + 1)) := by
        apply Nat.div_lt_of_lt_mul
        have hexp : (layerHp l - (ch + 1)).succ = layerHp l - ch := by omega
        rw [← Nat.pow_succ', hexp]; exact hcidx
      have hsh : cidx >>> 1 = cidx / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      rw [hsh] at hm2
      exact ihc (ch + 1) _ (cidx / 2) _ (by omega) hdiv hm2

set_option linter.constructorNameAsVariable false in
private theorem verifyHtLoop_queryAddr_inBounds (hash : Hash) (pos : Nat) (hpos : pos < 2 ^ HT_HEIGHT)
    (sig : Sig) (q : Query) (a : TreeAddr) (ha : queryAddr q = some a) :
    ∀ (rem l : Nat) (cur : Node), l + rem = HT_LAYERS →
      q ∈ queryTrace hash (verifyHtLoop pos sig rem l cur) → TreeAddrInBounds a := by
  intro rem
  induction rem with
  | zero => intro l cur _ h; rw [verifyHtLoop.eq_1, queryTrace_pure] at h; cases h
  | succ rem ih =>
    intro l cur hsum h
    have hl : l < HT_LAYERS := by omega
    have hl256 : l < 256 := by dsimp [HT_LAYERS] at hl; omega
    have htr := layerTree_lt_bound pos l hpos hl
    have htr64 : layerTree pos l < 2 ^ 64 :=
      lt_of_lt_of_le htr (Nat.pow_le_pow_right (by decide) (by dsimp [HT_HEIGHT]; omega))
    have hlf := layerLeaf_lt pos l
    have hlf65 : layerLeaf pos l < 65536 :=
      lt_of_lt_of_le hlf (le_trans (Nat.pow_le_pow_right (by decide)
        (by unfold layerHp; split_ifs <;> decide : layerHp l ≤ 9)) (by decide))
    rw [verifyHtLoop.eq_2, dif_pos hl, queryTrace_bind, queryTrace_hashNode,
      Finset.mem_union, Finset.mem_singleton] at h
    rcases h with rfl | h1
    · rw [queryAddr_qWotsDigest hl256 htr64 hlf65] at ha; cases ha
      exact ⟨hl, htr, hlf⟩
    · split_ifs at h1 with hbad
      · rw [queryTrace_pure] at h1; cases h1
      · rw [queryTrace_bind, Finset.mem_union] at h1
        rcases h1 with hwots | h2
        · exact verifyWotsLoop_queryAddr_inBounds hash sig l hl (layerTree pos l) (layerLeaf pos l)
            htr hlf _ q a ha WOTS_LEN 0 (fun _ => 0) (Nat.zero_add _) hwots
        · generalize evalWithAnswerFn hash (verifyWotsLoop sig l hl (layerTree pos l) (layerLeaf pos l)
              (hashLoNode (hash (qWotsDigest l (layerTree pos l) (layerLeaf pos l) (sig.wctr ⟨l, hl⟩).toNat cur)))
              WOTS_LEN 0 (fun _ => 0)) = ends at h2
          rw [queryTrace_bind, queryTrace_hashNode, Finset.mem_union, Finset.mem_singleton] at h2
          rcases h2 with rfl | h3
          · rw [queryAddr_qWotsCompress hl256 htr64 hlf65] at ha; cases ha
            exact ⟨hl, htr, hlf⟩
          · rw [queryTrace_bind, Finset.mem_union] at h3
            rcases h3 with hxmss | hnext
            · exact merkleClimb_xmss_queryAddr_inBounds hash l hl (layerTree pos l) htr q a ha
                (layerHp l) 0 _ (layerLeaf pos l) _ (Nat.zero_add _)
                (by rw [Nat.sub_zero]; exact hlf) hxmss
            · exact ih (l + 1) _ (by omega) hnext

/-- Every query made by `verifySpec` that has `queryAddr q = some a` satisfies `TreeAddrInBounds a`. -/
theorem verifySpec_queryAddr_inBounds (hash : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    ∀ q ∈ queryTrace hash (verifySpec msg pk sig),
      ∀ a : TreeAddr, queryAddr q = some a → TreeAddrInBounds a := by
  intro q hq a ha
  unfold verifySpec at hq
  rw [queryTrace_bind, queryTrace_queryH, evalWithAnswerFn_queryH, Finset.mem_union,
    Finset.mem_singleton] at hq
  rcases hq with rfl | hq1
  · have : queryAddr (qPrehash pk msg) = none := by
      unfold queryAddr
      have hw0 : queryWord (qPrehash pk msg) 0 = hdr0 3 0 0 0 := by
        unfold qPrehash query1; exact queryWord_queryOfWords (k := 0) _ ⟨0, by decide⟩
      simp [hw0, hdrDom_hdr0]
    rw [this] at ha; cases ha
  · rw [queryTrace_bind, queryTrace_queryH, evalWithAnswerFn_queryH, Finset.mem_union,
      Finset.mem_singleton] at hq1
    rcases hq1 with rfl | hq2
    · have : queryAddr (qMsgDigest sig.gCtr.toNat sig.r (hash (qPrehash pk msg))) = none := by
        unfold queryAddr
        have hw0 : queryWord (qMsgDigest sig.gCtr.toNat sig.r (hash (qPrehash pk msg))) 0 =
            hdr0 4 0 0 sig.gCtr.toNat := by
          unfold qMsgDigest query1; exact queryWord_queryOfWords (k := 0) _ ⟨0, by decide⟩
        simp [hw0, hdrDom_hdr0]
      rw [this] at ha; cases ha
    · set dig := hash (qMsgDigest sig.gCtr.toNat sig.r (hash (qPrehash pk msg)))
      split_ifs at hq2 with hnpow
      · rw [queryTrace_pure] at hq2; cases hq2
      · set pos := digestPos dig
        have hpos : pos < 2 ^ HT_HEIGHT := digestPos_lt dig
        have htr0 : layerTree pos 0 < 2 ^ (HT_HEIGHT - 9) := by
          have := layerTree_lt_bound pos 0 hpos (by decide)
          simpa [layerShift, layerHp] using this
        have htr0_64 : layerTree pos 0 < 2 ^ 64 :=
          lt_of_lt_of_le htr0 (Nat.pow_le_pow_right (by decide) (by decide))
        have hlf0 : layerLeaf pos 0 < 512 := by
          have := layerLeaf_lt pos 0; unfold layerHp at this; simpa using this
        rw [queryTrace_bind, Finset.mem_union] at hq2
        rcases hq2 with hfors | hq3
        · exact verifyForsLoop_queryAddr_inBounds hash dig (layerTree pos 0) (layerLeaf pos 0)
            htr0 hlf0 sig q a ha FORS_TREES 0 (fun _ => 0) (Nat.zero_add _) hfors
        · rw [queryTrace_bind, queryTrace_hashNode, Finset.mem_union, Finset.mem_singleton] at hq3
          rcases hq3 with rfl | hq4
          · rw [queryAddr_qForsCompress htr0_64 (by omega)] at ha; cases ha
            exact ⟨htr0, hlf0⟩
          · rw [queryTrace_bind, Finset.mem_union] at hq4
            rcases hq4 with hht | htail
            · exact verifyHtLoop_queryAddr_inBounds hash pos hpos sig q a ha
                HT_LAYERS 0 _ (Nat.zero_add _) hht
            · generalize evalWithAnswerFn hash (verifyHtLoop pos sig HT_LAYERS 0 _) = htOpt at htail
              cases htOpt <;> (rw [queryTrace_pure] at htail; cases htail)

end ShrincsGolfCandidate.SecurityTape

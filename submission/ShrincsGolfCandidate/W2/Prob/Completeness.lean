import ShrincsGolfCandidate.W2.Prob.Avoids
import ShrincsGolfCandidate.W2.Prob.Cutoff
import ShrincsGolfCandidate.W2.Prob.Rates

/-!
# Wave 2 Completeness Over All `2^256` Messages via Potential-Function Cache Invariant

Proves:
`specEveryMessageSucceeds_completeness : ∀ sk, 1 - FAILURE ≤ Pr[= true | withRandomOracle (specEveryMessageSucceeds sk)]`
-/

namespace ShrincsGolfCandidate.W2.Prob
open OracleComp OracleSpec ShrincsGolf OracleComp.EvalDist ShrincsGolfCandidate.W2.Spec
open scoped ENNReal

/-! ### 1. General probability bind-split & complement helpers -/

theorem probEvent_bind_split {α β : Type} (mx : ProbComp α) (my : α → ProbComp β)
    (p : α → Bool) (q : β → Prop) [DecidablePred q] (A B : ℝ≥0∞)
    (hfail : Pr[fun x => p x = false | mx] ≤ A)
    (hsucc : ∀ x ∈ support mx, p x = true → Pr[q | my x] ≤ B) :
    Pr[q | mx >>= my] ≤ A + B := by
  rw [probEvent_bind_eq_tsum]
  calc ∑' x, Pr[= x | mx] * Pr[q | my x]
      ≤ ∑' x, Pr[= x | mx] * (if p x = false then 1 else B) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ support mx
        · cases hp : p x
          · simp only [↓reduceIte, mul_one]
            exact mul_le_of_le_one_right' probEvent_le_one
          · simp only [Bool.true_eq_false, ↓reduceIte]
            gcongr
            exact hsucc x hx hp
        · rw [(probOutput_eq_zero_iff mx x).mpr hx, zero_mul, zero_mul]
    _ = ∑' x, ((if p x = false then Pr[= x | mx] else 0) +
               (if p x = false then 0 else Pr[= x | mx] * B)) := by
        refine tsum_congr fun x => by cases p x <;> simp
    _ = (∑' x, if p x = false then Pr[= x | mx] else 0) +
          (∑' x, if p x = false then 0 else Pr[= x | mx] * B) := ENNReal.tsum_add
    _ ≤ Pr[fun x => p x = false | mx] + (∑' x, Pr[= x | mx]) * B := by
        gcongr
        · rw [probEvent_eq_tsum_ite]
        · rw [← ENNReal.tsum_mul_right]
          exact ENNReal.tsum_le_tsum fun x => by cases p x <;> simp
    _ ≤ A + 1 * B := by
        gcongr
        exact tsum_probOutput_le_one
    _ = A + B := by rw [one_mul]

theorem probEvent_bind_le {α β : Type} (mx : ProbComp α) (my : α → ProbComp β)
    (q : β → Prop) [DecidablePred q] (B : ℝ≥0∞)
    (h : ∀ x ∈ support mx, Pr[q | my x] ≤ B) :
    Pr[q | mx >>= my] ≤ B := by
  have h0 := probEvent_bind_split mx my (fun _ => true) q 0 B (by simp) (fun x hx _ => h x hx)
  simpa using h0

theorem probOutput_true_ge_of_false_le (mx : ProbComp Bool) {ε : ℝ≥0∞}
    (hfalse : Pr[= false | mx] ≤ ε) :
    1 - ε ≤ Pr[= true | mx] := by
  have hsum : Pr[= true | mx] + Pr[= false | mx] = 1 := by
    have h1 : ∑' b : Bool, Pr[= b | mx] = 1 := by
      rw [tsum_probOutput_eq_sub mx, probFailure_eq_zero (mx := mx), tsub_zero]
    rw [tsum_fintype, Fintype.sum_bool] at h1
    exact h1
  have hle : (1 : ℝ≥0∞) ≤ Pr[= true | mx] + ε := by
    calc (1 : ℝ≥0∞) = Pr[= true | mx] + Pr[= false | mx] := hsum.symm
      _ ≤ Pr[= true | mx] + ε := by gcongr
  exact tsub_le_iff_right.mpr hle

/-! ### 2. Finite WOTS+C instance index `WotsInst` and deterministic message roots -/

/-- The `2^44 + 2^35 + 2^26 + 2^17 + 2^8` WOTS+C keypair instances across all 5 hypertree layers. -/
abbrev WotsInst := (l : Fin 5) × Fin (2 ^ layerTreeBits l) × Fin (2 ^ layerHeight l)

theorem card_wotsInst : Fintype.card WotsInst = WOTS_INST_COUNT := by
  have h1 : Fintype.card WotsInst =
      ∑ l : Fin 5, Fintype.card (Fin (2 ^ layerTreeBits l) × Fin (2 ^ layerHeight l)) :=
    Fintype.card_sigma
  rw [h1]
  have h2 : ∀ l : Fin 5,
      Fintype.card (Fin (2 ^ layerTreeBits l) × Fin (2 ^ layerHeight l)) =
        2 ^ layerTreeBits l * 2 ^ layerHeight l := fun l => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp_rw [h2]
  rw [Fin.sum_univ_five]
  simp only [layerTreeBits, layerHeight, WOTS_INST_COUNT]
  norm_num

/-- WOTS+C instance visited at layer `l` for hypertree leaf position `pos : BitVec 44`. -/
def posInst (pos : BitVec 44) (l : Fin 5) : WotsInst :=
  ⟨l, ⟨layerTreeIdx pos l, layerTreeIdx_lt pos l⟩, ⟨layerLeafIdx pos l, layerLeafIdx_lt pos l⟩⟩

theorem qDigestC_ne_of_inst_ne {inst₁ inst₂ : WotsInst} (hne : inst₁ ≠ inst₂)
    (mr₁ mr₂ : Bytes 16) (c₁ c₂ : Bytes 3) :
    qDigestC (layerByte inst₁.1) (addr48 inst₁.2.1.val) (addr16 inst₁.2.2.val) mr₁ c₁ ≠
    qDigestC (layerByte inst₂.1) (addr48 inst₂.2.1.val) (addr16 inst₂.2.2.val) mr₂ c₂ := by
  intro heq
  rcases qDigestC_inj.mp heq with ⟨hl, htr, hlf, _, _⟩
  have hl' : inst₁.1 = inst₂.1 := layerByte_inj hl
  rcases inst₁ with ⟨l₁, tr₁, lf₁⟩
  rcases inst₂ with ⟨l₂, tr₂, lf₂⟩
  dsimp only at hl' htr hlf
  subst hl'
  have htr_lt : ∀ x : Fin (2 ^ layerTreeBits l₁), x.val < 2 ^ 48 := fun x => by
    have hx := x.isLt
    fin_cases l₁ <;> simp only [layerTreeBits] at hx <;> omega
  have hlf_lt : ∀ x : Fin (2 ^ layerHeight l₁), x.val < 2 ^ 16 := fun x => by
    have hx := x.isLt
    fin_cases l₁ <;> simp only [layerHeight] at hx <;> omega
  have htr' : tr₁.val = tr₂.val := by
    have h := congrArg BitVec.toNat htr
    simp only [addr48, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (htr_lt tr₁),
      Nat.mod_eq_of_lt (htr_lt tr₂)] at h
    exact h
  have hlf' : lf₁.val = lf₂.val := by
    have h := congrArg BitVec.toNat hlf
    simp only [addr16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlf_lt lf₁),
      Nat.mod_eq_of_lt (hlf_lt lf₂)] at h
    exact h
  exact hne (by congr 1; exact Prod.ext (Fin.ext htr') (Fin.ext hlf'))

/-- Deterministic `msgRoot` signed by WOTS+C instance `inst`. -/
def instMsgRoot (sk : SecretKey) : WotsInst → OracleComp HashSpec (Bytes 16)
  | ⟨⟨0, _⟩, tr, lf⟩ => forsRootPure (BitVec.ofNat 44 (tr.val * 2 ^ 9 + lf.val)) sk
  | ⟨⟨1, _⟩, tr, lf⟩ => xmssTreeRoot (0 : Fin 5) (tr.val * 2 ^ 9 + lf.val) sk 9 0
  | ⟨⟨2, _⟩, tr, lf⟩ => xmssTreeRoot (1 : Fin 5) (tr.val * 2 ^ 9 + lf.val) sk 9 0
  | ⟨⟨3, _⟩, tr, lf⟩ => xmssTreeRoot (2 : Fin 5) (tr.val * 2 ^ 9 + lf.val) sk 9 0
  | ⟨⟨4, _⟩, tr, lf⟩ => xmssTreeRoot (3 : Fin 5) (tr.val * 2 ^ 8 + lf.val) sk 9 0

theorem instMsgRoot_posInst_0 (sk : SecretKey) (pos : BitVec 44) :
    instMsgRoot sk (posInst pos 0) = forsRootPure pos sk := by
  dsimp only [instMsgRoot, posInst]
  refine congrArg (fun p => forsRootPure p sk) ?_
  apply BitVec.eq_of_toNat_eq
  have hlt := pos.isLt
  have heq : layerTreeIdx pos 0 * 2 ^ 9 + layerLeafIdx pos 0 = pos.toNat := by
    simp only [layerTreeIdx, layerLeafIdx, layerPos, layerPosShift, layerHeight,
      Nat.pow_zero, Nat.div_one]
    omega
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem instMsgRoot_posInst_1 (sk : SecretKey) (pos : BitVec 44) :
    instMsgRoot sk (posInst pos 1) = xmssTreeRoot 0 (layerTreeIdx pos 0) sk 9 0 := by
  dsimp only [instMsgRoot, posInst]
  refine congrArg (fun t => xmssTreeRoot 0 t sk 9 0) ?_
  simp only [layerTreeIdx, layerLeafIdx, layerPos, layerPosShift, layerHeight,
    Nat.pow_zero, Nat.div_one]
  omega

theorem instMsgRoot_posInst_2 (sk : SecretKey) (pos : BitVec 44) :
    instMsgRoot sk (posInst pos 2) = xmssTreeRoot 1 (layerTreeIdx pos 1) sk 9 0 := by
  dsimp only [instMsgRoot, posInst]
  refine congrArg (fun t => xmssTreeRoot 1 t sk 9 0) ?_
  simp only [layerTreeIdx, layerLeafIdx, layerPos, layerPosShift, layerHeight,
    Nat.div_div_eq_div_mul]
  have h18 : 2 ^ 9 * 2 ^ 9 = 2 ^ 18 := by norm_num
  rw [h18]
  omega

theorem instMsgRoot_posInst_3 (sk : SecretKey) (pos : BitVec 44) :
    instMsgRoot sk (posInst pos 3) = xmssTreeRoot 2 (layerTreeIdx pos 2) sk 9 0 := by
  dsimp only [instMsgRoot, posInst]
  refine congrArg (fun t => xmssTreeRoot 2 t sk 9 0) ?_
  simp only [layerTreeIdx, layerLeafIdx, layerPos, layerPosShift, layerHeight,
    Nat.div_div_eq_div_mul]
  have h27 : 2 ^ 18 * 2 ^ 9 = 2 ^ 27 := by norm_num
  rw [h27]
  omega

theorem instMsgRoot_posInst_4 (sk : SecretKey) (pos : BitVec 44) :
    instMsgRoot sk (posInst pos 4) = xmssTreeRoot 3 (layerTreeIdx pos 3) sk 9 0 := by
  dsimp only [instMsgRoot, posInst]
  refine congrArg (fun t => xmssTreeRoot 3 t sk 9 0) ?_
  simp only [layerTreeIdx, layerLeafIdx, layerPos, layerPosShift, layerHeight,
    Nat.div_div_eq_div_mul]
  have h36 : 2 ^ 27 * 2 ^ 9 = 2 ^ 36 := by norm_num
  rw [h36]
  omega

/-! ### 3. Potential-function cache invariant `CacheInv` -/

def powInp (msg : Message) (r : Bytes 17) (k : ℕ) : Query :=
  qHmsg (BitVec.ofNat 32 k) msg r

def wotsInp (inst : WotsInst) (msgRoot : Bytes 16) (k : ℕ) : Query :=
  qDigestC (layerByte inst.1) (addr48 inst.2.1.val) (addr16 inst.2.2.val) msgRoot (BitVec.ofNat 24 k)

theorem queryTag_powInp (msg : Message) (r : Bytes 17) (k : ℕ) :
    queryTag (powInp msg r k) = TAG_HMSG :=
  queryTag_qHmsg _ _ _

theorem queryTag_wotsInp (inst : WotsInst) (msgRoot : Bytes 16) (k : ℕ) :
    queryTag (wotsInp inst msgRoot k) = TAG_DIGESTC :=
  queryTag_qDigestC _ _ _ _ _

def PowUntouched (m : Message) (σ : QueryCache HashSpec) : Prop :=
  ∀ r : Bytes 17, Fresh (powInp m r) T_POW 0 σ

def InstUntouched (inst : WotsInst) (σ : QueryCache HashSpec) : Prop :=
  ∀ msgRoot : Bytes 16, Fresh (wotsInp inst msgRoot) T_WOTS 0 σ

def InstCachedWin (sk : SecretKey) (inst : WotsInst) (σ : QueryCache HashSpec) : Prop :=
  ∃ (msgRoot : Bytes 16) (w : Bytes 3 × BitVec 256) (n : ℕ),
    (∀ σ', CacheExtends σ σ' →
      (simulateQ HashSpec.randomOracle (instMsgRoot sk inst)).run σ' = pure (msgRoot, σ')) ∧
    (∀ σ', CacheExtends σ σ' →
      (simulateQ HashSpec.randomOracle
        (wotsGrind inst.1 inst.2.1.val inst.2.2.val msgRoot)).run σ' = pure ((some w, n), σ'))

theorem InstCachedWin.extends {sk : SecretKey} {inst : WotsInst} {σ σ' : QueryCache HashSpec}
    (h : InstCachedWin sk inst σ) (hext : CacheExtends σ σ') :
    InstCachedWin sk inst σ' := by
  rcases h with ⟨mr, w, n, hmr, hw⟩
  exact ⟨mr, w, n,
    fun σ'' h' => hmr σ'' (hext.trans h'),
    fun σ'' h' => hw σ'' (hext.trans h')⟩

structure CacheInv (sk : SecretKey) (ms : List Message) (U : Finset WotsInst)
    (σ : QueryCache HashSpec) : Prop where
  nodup : ms.Nodup
  powFresh : ∀ m ∈ ms, PowUntouched m σ
  wotsFresh : ∀ inst ∈ U, InstUntouched inst σ
  wotsWon : ∀ inst, inst ∉ U → InstCachedWin sk inst σ

theorem CacheInv.preserve {α : Type} {c : OracleComp HashSpec α}
    {sk : SecretKey} {ms : List Message} {U : Finset WotsInst}
    {σ σ' : QueryCache HashSpec} {x : α}
    (hinv : CacheInv sk ms U σ)
    (hmem : (x, σ') ∈ support ((simulateQ HashSpec.randomOracle c).run σ))
    (hpow : ∀ m ∈ ms, ∀ r k, k < T_POW → AvoidsQuery (powInp m r k) c)
    (hwots : ∀ inst ∈ U, ∀ mr k, k < T_WOTS → AvoidsQuery (wotsInp inst mr k) c) :
    CacheInv sk ms U σ' := by
  have hext : CacheExtends σ σ' := simulateQ_randomOracle_extends c σ (x, σ') hmem
  refine ⟨hinv.nodup, ?_, ?_, ?_⟩
  · intro m hm r
    exact avoidsQuery_preserves_fresh (fun k hk => by simpa using hpow m hm r k hk)
      (hinv.powFresh m hm r) hmem
  · intro inst hinst mr
    exact avoidsQuery_preserves_fresh (fun k hk => by simpa using hwots inst hinst mr k hk)
      (hinv.wotsFresh inst hinst mr) hmem
  · intro inst hni
    exact (hinv.wotsWon inst hni).extends hext

theorem CacheInv.empty (sk : SecretKey) (ms : List Message) (hnd : ms.Nodup) :
    CacheInv sk ms Finset.univ ∅ := by
  refine ⟨hnd, ?_, ?_, ?_⟩
  · intro _ _ _ _ _; rfl
  · intro _ _ _ _ _; rfl
  · intro inst hni; exact absurd (Finset.mem_univ inst) hni

/-! ### 4. Single-layer hypertree potential step -/

theorem htLayerSign_potential_step {β : Type}
    (sk : SecretKey) (ms : List Message)
    (l : Fin 5) (hp : Nat)
    (treeIdx leafIdx : Nat) (htr : treeIdx < 2 ^ layerTreeBits l) (hlf : leafIdx < 2 ^ layerHeight l)
    (msgRoot : Bytes 16) (U : Finset WotsInst) (σ : QueryCache HashSpec)
    (cont : (Option (Bytes 16 × LayerSig hp) × Nat) × QueryCache HashSpec → ProbComp β)
    (bad : β → Prop) [DecidablePred bad] (B : ℝ≥0∞)
    (hinv : CacheInv sk ms U σ)
    (hroot : ∀ σ', CacheExtends σ σ' →
      (simulateQ HashSpec.randomOracle (instMsgRoot sk ⟨l, ⟨treeIdx, htr⟩, ⟨leafIdx, hlf⟩⟩)).run σ' =
        pure (msgRoot, σ'))
    (hcont : ∀ (root : Bytes 16) (lsig : LayerSig hp) (c : Nat)
        (σ' : QueryCache HashSpec),
      ((some (root, lsig), c), σ') ∈
        support ((simulateQ HashSpec.randomOracle
          (htLayerSign l hp treeIdx leafIdx sk msgRoot)).run σ) →
      CacheExtends σ σ' →
      CacheInv sk ms (U.erase ⟨l, ⟨treeIdx, htr⟩, ⟨leafIdx, hlf⟩⟩) σ' →
      (∀ σ'', CacheExtends σ' σ'' →
        (simulateQ HashSpec.randomOracle
          (xmssTreeRoot l treeIdx sk hp 0)).run σ'' = pure (root, σ'')) →
      Pr[bad | cont ((some (root, lsig), c), σ')] ≤
        B + ((U.erase ⟨l, ⟨treeIdx, htr⟩, ⟨leafIdx, hlf⟩⟩).card : ℝ≥0∞) * badProb wotsDigestGood ^ T_WOTS) :
    Pr[bad | (simulateQ HashSpec.randomOracle
        (htLayerSign l hp treeIdx leafIdx sk msgRoot)).run σ >>= cont] ≤
      B + (U.card : ℝ≥0∞) * badProb wotsDigestGood ^ T_WOTS := by
  let inst : WotsInst := ⟨l, ⟨treeIdx, htr⟩, ⟨leafIdx, hlf⟩⟩
  unfold htLayerSign
  rw [simulateQ_bind, StateT.run_bind, bind_assoc]
  have hxmss : ∀ (wotsCtr : Bytes 3) (dig : BitVec 256) (trials : Nat)
      (σ_w : QueryCache HashSpec),
      ((some (wotsCtr, dig), trials), σ_w) ∈
        support ((simulateQ HashSpec.randomOracle
          (wotsGrind l treeIdx leafIdx msgRoot)).run σ) →
      CacheExtends σ σ_w →
      CacheInv sk ms (U.erase inst) σ_w →
      Pr[bad | (simulateQ HashSpec.randomOracle (do
          let (root, auth, sigOpt) ←
            xmssTree l treeIdx sk leafIdx (some (wotsDigit dig)) hp 0
          let wotsSig := sigOpt.getD (fun _ => 0#128)
          pure (some (root, ⟨wotsCtr, wotsSig, auth⟩),
            trials + xmssTreeCompressions hp))).run σ_w >>= cont] ≤
        B + ((U.erase inst).card : ℝ≥0∞) * badProb wotsDigestGood ^ T_WOTS := by
    intro wotsCtr dig trials σ_w hw_mem hext_w hinv_w
    rw [simulateQ_bind, StateT.run_bind, bind_assoc]
    refine probEvent_bind_le _ _ _ _ fun r hr => ?_
    rcases r with ⟨⟨root, auth, sigOpt⟩, σ'⟩
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    have hext_x : CacheExtends σ_w σ' := simulateQ_randomOracle_extends _ σ_w _ hr
    have hinv' : CacheInv sk ms (U.erase inst) σ' := by
      refine hinv_w.preserve hr ?_ ?_
      · intro m _ r k _
        exact avoidsQuery_xmssTree (notXmssTag_of_hmsg (queryTag_powInp m r k))
          l treeIdx sk leafIdx (some (wotsDigit dig)) hp 0
      · intro inst' _ mr k _
        exact avoidsQuery_xmssTree (notXmssTag_of_digestC (queryTag_wotsInp inst' mr k))
          l treeIdx sk leafIdx (some (wotsDigit dig)) hp 0
    have hrep_root : ∀ σ'', CacheExtends σ' σ'' →
        (simulateQ HashSpec.randomOracle
          (xmssTreeRoot l treeIdx sk hp 0)).run σ'' = pure (root, σ'') := by
      intro σ'' hext''
      exact simulateQ_randomOracle_replay_fst
        (xmssTree_fst_eq_root l treeIdx sk leafIdx (some (wotsDigit dig)) hp 0)
        hr hext''
    have hlayer_mem :
        ((some (root, ⟨wotsCtr, sigOpt.getD (fun _ => 0#128), auth⟩),
            trials + xmssTreeCompressions hp), σ') ∈
          support ((simulateQ HashSpec.randomOracle
            (htLayerSign l hp treeIdx leafIdx sk msgRoot)).run σ) := by
      unfold htLayerSign
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
      refine ⟨((some (wotsCtr, dig), trials), σ_w), hw_mem, ?_⟩
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
      refine ⟨((root, auth, sigOpt), σ'), hr, ?_⟩
      simp [simulateQ_pure, StateT.run_pure]
    exact hcont root ⟨wotsCtr, sigOpt.getD (fun _ => 0#128), auth⟩
      (trials + xmssTreeCompressions hp) σ' hlayer_mem (hext_w.trans hext_x) hinv' hrep_root
  by_cases hmemU : inst ∈ U
  · have hcard : ((U.erase inst).card : ℝ≥0∞) + 1 = (U.card : ℝ≥0∞) := by
      exact_mod_cast Finset.card_erase_add_one hmemU
    have hfail_grind :
        Pr[fun p : (Option (Bytes 3 × BitVec 256) × Nat) × QueryCache HashSpec =>
            p.1.1.isSome = false |
          (simulateQ HashSpec.randomOracle
            (wotsGrind l treeIdx leafIdx msgRoot)).run σ] ≤
          badProb wotsDigestGood ^ T_WOTS := by
      have hmap := wotsGrindLoop_map_eq_grind l treeIdx leafIdx msgRoot T_WOTS 0
      have hgrind := grind_fail
        (fun k => qDigestC (layerByte l) (addr48 treeIdx) (addr16 leafIdx) msgRoot
          (BitVec.ofNat 24 k))
        wotsDigestGood T_WOTS 0 σ
        (injOnRange_qDigestC l treeIdx leafIdx msgRoot)
        (hinv.wotsFresh inst hmemU msgRoot)
      have hev :
          Pr[fun p : (Option (Bytes 3 × BitVec 256) × Nat) × QueryCache HashSpec =>
              p.1.1.isSome = false |
            (simulateQ HashSpec.randomOracle
              (wotsGrind l treeIdx leafIdx msgRoot)).run σ] =
          Pr[fun p : (Bool × Nat) × QueryCache HashSpec => p.1.1 = false |
            (simulateQ HashSpec.randomOracle
              (grind (fun k => qDigestC (layerByte l) (addr48 treeIdx) (addr16 leafIdx)
                msgRoot (BitVec.ofNat 24 k)) wotsDigestGood T_WOTS 0)).run σ] := by
        rw [← hmap, simulateQ_map, StateT.run_map, probEvent_map]
        rfl
      rw [hev, hgrind]
    have hsplit := probEvent_bind_split
      ((simulateQ HashSpec.randomOracle (wotsGrind l treeIdx leafIdx msgRoot)).run σ)
      (fun p => (simulateQ HashSpec.randomOracle (match p.1.1 with
          | none => pure (none, p.1.2)
          | some (wotsCtr, dig) => do
              let (root, auth, sigOpt) ←
                xmssTree l treeIdx sk leafIdx (some (wotsDigit dig)) hp 0
              let wotsSig := sigOpt.getD (fun _ => 0#128)
              pure (some (root, ⟨wotsCtr, wotsSig, auth⟩),
                p.1.2 + xmssTreeCompressions hp))).run p.2 >>= cont)
      (fun p => p.1.1.isSome)
      bad
      (badProb wotsDigestGood ^ T_WOTS)
      (B + ((U.erase inst).card : ℝ≥0∞) * badProb wotsDigestGood ^ T_WOTS)
      hfail_grind
      (by
        intro p hp hsome
        rcases p with ⟨⟨digOpt, trials⟩, σ_w⟩
        cases digOpt with
        | none => simp at hsome
        | some w =>
            rcases w with ⟨wotsCtr, dig⟩
            have hext_w : CacheExtends σ σ_w := simulateQ_randomOracle_extends _ σ _ hp
            have hinv_w : CacheInv sk ms (U.erase inst) σ_w := by
              refine ⟨hinv.nodup, ?_, ?_, ?_⟩
              · intro m hm r
                exact avoidsQuery_preserves_fresh
                  (fun k _ => avoidsQuery_wotsGrind_of_tag l treeIdx leafIdx msgRoot
                    (by rw [queryTag_powInp]; decide))
                  (hinv.powFresh m hm r) hp
              · intro inst' hinst' mr
                have hne : inst' ≠ inst := (Finset.mem_erase.mp hinst').1
                have hinU : inst' ∈ U := (Finset.mem_erase.mp hinst').2
                exact avoidsQuery_preserves_fresh
                  (fun k _ => avoidsQuery_wotsGrind l treeIdx leafIdx msgRoot
                    fun c => qDigestC_ne_of_inst_ne hne mr msgRoot (BitVec.ofNat 24 (0 + k)) c)
                  (hinv.wotsFresh inst' hinU mr) hp
              · intro inst' hni
                by_cases heq : inst' = inst
                · subst heq
                  refine ⟨msgRoot, (wotsCtr, dig), trials,
                    fun σ'' h'' => hroot σ'' (hext_w.trans h''),
                    fun σ'' h'' => simulateQ_randomOracle_replay _ σ _ σ_w hp σ'' h''⟩
                · have hniU : inst' ∉ U := fun h => hni (Finset.mem_erase.mpr ⟨heq, h⟩)
                  exact (hinv.wotsWon inst' hniU).extends hext_w
            exact hxmss wotsCtr dig trials σ_w hp hext_w hinv_w)
    calc Pr[bad | _]
        ≤ badProb wotsDigestGood ^ T_WOTS +
            (B + ((U.erase inst).card : ℝ≥0∞) * badProb wotsDigestGood ^ T_WOTS) := hsplit
      _ = B + (((U.erase inst).card : ℝ≥0∞) + 1) * badProb wotsDigestGood ^ T_WOTS := by ring
      _ = B + (U.card : ℝ≥0∞) * badProb wotsDigestGood ^ T_WOTS := by rw [hcard]
  · have herase : U.erase inst = U := Finset.erase_eq_of_notMem hmemU
    rcases hinv.wotsWon inst hmemU with ⟨mr₀, ⟨wotsCtr, dig⟩, trials, hmr₀, hgrind₀⟩
    have hmr_eq : msgRoot = mr₀ := by
      have h1 := hroot σ (CacheExtends.refl σ)
      have h2 := hmr₀ σ (CacheExtends.refl σ)
      have hpure : (pure (msgRoot, σ) : ProbComp _) = pure (mr₀, σ) := h1.symm.trans h2
      have hmem : (msgRoot, σ) ∈ support (pure (mr₀, σ) : ProbComp _) := by
        rw [← hpure]; simp
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      exact hmem.1
    have hw_mem₀ : ((some (wotsCtr, dig), trials), σ) ∈
        support ((simulateQ HashSpec.randomOracle
          (wotsGrind l treeIdx leafIdx msgRoot)).run σ) := by
      rw [hmr_eq, hgrind₀ σ (CacheExtends.refl σ)]; simp
    rw [hmr_eq, hgrind₀ σ (CacheExtends.refl σ), pure_bind]
    have hinv_e : CacheInv sk ms (U.erase inst) σ := by rwa [herase]
    have hres := hxmss wotsCtr dig trials σ (by simpa [hmr_eq] using hw_mem₀) (CacheExtends.refl σ) hinv_e
    rwa [herase] at hres

/-! ### 5. Full 5-layer `htSign` potential step -/

def erasePos (U : Finset WotsInst) (pos : BitVec 44) : Finset WotsInst :=
  ((((U.erase (posInst pos 0)).erase (posInst pos 1)).erase (posInst pos 2)).erase
    (posInst pos 3)).erase (posInst pos 4)

theorem posInst_not_mem_erasePos (U : Finset WotsInst) (pos : BitVec 44) (l : Fin 5) :
    posInst pos l ∉ erasePos U pos := by
  unfold erasePos
  fin_cases l <;> simp

theorem htSign_potential_step {β : Type}
    (sk : SecretKey) (ms : List Message) (pos : BitVec 44) (forsRoot : Bytes 16)
    (U : Finset WotsInst) (σ : QueryCache HashSpec)
    (cont : (Option HtSig × Nat) × QueryCache HashSpec → ProbComp β)
    (bad : β → Prop) [DecidablePred bad] (B : ℝ≥0∞)
    (hinv : CacheInv sk ms U σ)
    (hfors : ∀ σ', CacheExtends σ σ' →
      (simulateQ HashSpec.randomOracle (forsRootPure pos sk)).run σ' = pure (forsRoot, σ'))
    (hcont : ∀ (htSig : HtSig) (c : Nat) (σ' : QueryCache HashSpec),
      ((some htSig, c), σ') ∈
        support ((simulateQ HashSpec.randomOracle (htSign sk pos forsRoot)).run σ) →
      CacheExtends σ σ' →
      CacheInv sk ms (erasePos U pos) σ' →
      Pr[bad | cont ((some htSig, c), σ')] ≤
        B + ((erasePos U pos).card : ℝ≥0∞) * badProb wotsDigestGood ^ T_WOTS) :
    Pr[bad | (simulateQ HashSpec.randomOracle (htSign sk pos forsRoot)).run σ >>= cont] ≤
      B + (U.card : ℝ≥0∞) * badProb wotsDigestGood ^ T_WOTS := by
  unfold htSign
  rw [simulateQ_bind, StateT.run_bind, bind_assoc]
  refine htLayerSign_potential_step sk ms 0 9
    (layerTreeIdx pos 0) (layerLeafIdx pos 0) (layerTreeIdx_lt pos 0) (layerLeafIdx_lt pos 0)
    forsRoot U σ _ bad B hinv
    (fun σ' h' => by
      have hEq : instMsgRoot sk (posInst pos 0) = _ := instMsgRoot_posInst_0 sk pos
      exact (congrArg (fun c => (simulateQ HashSpec.randomOracle c).run σ') hEq).trans (hfors σ' h')) ?_
  intro root0 s0 c0 σ0 hmem0 hext0 hinv0 hrep0
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  refine htLayerSign_potential_step sk ms 1 9
    (layerTreeIdx pos 1) (layerLeafIdx pos 1) (layerTreeIdx_lt pos 1) (layerLeafIdx_lt pos 1)
    root0 _ σ0 _ bad B hinv0
    (fun σ' h' => by
      have hEq : instMsgRoot sk (posInst pos 1) = _ := instMsgRoot_posInst_1 sk pos
      exact (congrArg (fun c => (simulateQ HashSpec.randomOracle c).run σ') hEq).trans (hrep0 σ' h')) ?_
  intro root1 s1 c1 σ1 hmem1 hext1 hinv1 hrep1
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  refine htLayerSign_potential_step sk ms 2 9
    (layerTreeIdx pos 2) (layerLeafIdx pos 2) (layerTreeIdx_lt pos 2) (layerLeafIdx_lt pos 2)
    root1 _ σ1 _ bad B hinv1
    (fun σ' h' => by
      have hEq : instMsgRoot sk (posInst pos 2) = _ := instMsgRoot_posInst_2 sk pos
      exact (congrArg (fun c => (simulateQ HashSpec.randomOracle c).run σ') hEq).trans (hrep1 σ' h')) ?_
  intro root2 s2 c2 σ2 hmem2 hext2 hinv2 hrep2
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  refine htLayerSign_potential_step sk ms 3 9
    (layerTreeIdx pos 3) (layerLeafIdx pos 3) (layerTreeIdx_lt pos 3) (layerLeafIdx_lt pos 3)
    root2 _ σ2 _ bad B hinv2
    (fun σ' h' => by
      have hEq : instMsgRoot sk (posInst pos 3) = _ := instMsgRoot_posInst_3 sk pos
      exact (congrArg (fun c => (simulateQ HashSpec.randomOracle c).run σ') hEq).trans (hrep2 σ' h')) ?_
  intro root3 s3 c3 σ3 hmem3 hext3 hinv3 hrep3
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  refine htLayerSign_potential_step sk ms 4 8
    (layerTreeIdx pos 4) (layerLeafIdx pos 4) (layerTreeIdx_lt pos 4) (layerLeafIdx_lt pos 4)
    root3 _ σ3 _ bad B hinv3
    (fun σ' h' => by
      have hEq : instMsgRoot sk (posInst pos 4) = _ := instMsgRoot_posInst_4 sk pos
      exact (congrArg (fun c => (simulateQ HashSpec.randomOracle c).run σ') hEq).trans (hrep3 σ' h')) ?_
  intro root4 s4 c4 σ4 hmem4 hext4 hinv4 _
  simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  have hht_mem : ((some ⟨s0, s1, s2, s3, s4⟩, c0 + c1 + c2 + c3 + c4), σ4) ∈
      support ((simulateQ HashSpec.randomOracle (htSign sk pos forsRoot)).run σ) := by
    unfold htSign
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
    refine ⟨((some (root0, s0), c0), σ0), hmem0, ?_⟩
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
    refine ⟨((some (root1, s1), c1), σ1), hmem1, ?_⟩
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
    refine ⟨((some (root2, s2), c2), σ2), hmem2, ?_⟩
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
    refine ⟨((some (root3, s3), c3), σ3), hmem3, ?_⟩
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
    refine ⟨((some (root4, s4), c4), σ4), hmem4, ?_⟩
    simp [simulateQ_pure, StateT.run_pure]
  exact hcont ⟨s0, s1, s2, s3, s4⟩ (c0 + c1 + c2 + c3 + c4) σ4 hht_mem
    ((((hext0.trans hext1).trans hext2).trans hext3).trans hext4) hinv4

/-! ### 6. Loop equivalence, flattened `specHonestOk`, and verification post-step -/

def allHonestAux (sk : SecretKey) : List Message → Bool → OracleComp HashSpec Bool
  | [], acc => pure acc
  | m :: ms, acc => do
      let res ← specHonest sk m
      allHonestAux sk ms (acc && res.success)

theorem forIn_specHonest_eq (sk : SecretKey) :
    ∀ (L : List Message) (acc : Bool),
      (forIn L acc fun message allSucceeded => do
        let result ← specHonest sk message
        pure (ForInStep.yield (allSucceeded && result.success))) =
      allHonestAux sk L acc
  | [], _ => rfl
  | m :: ms, acc => by
      rw [List.forIn_cons]
      simp only [bind_assoc, pure_bind, forIn_specHonest_eq sk ms, allHonestAux]

theorem specEveryMessageSucceeds_eq_allHonestAux (sk : SecretKey) :
    specEveryMessageSucceeds sk = allHonestAux sk (Finset.univ : Finset Message).toList true := by
  unfold specEveryMessageSucceeds
  simp only [forIn_specHonest_eq, bind_pure]

/-- Success-only projection of `specHonest sk m`, stripping all `compressions` bookkeeping. -/
def specHonestOk (sk : SecretKey) (m : Message) : OracleComp HashSpec Bool := do
  let pk ← keygenCore sk
  let r ← hashR sk m
  let (powOpt, _) ← powGrind m r
  match powOpt with
  | none => pure false
  | some (powCtr, hmsgDig) => do
      let (forsRoot, forsSig) ← forsSign (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) sk
      let (htOpt, _) ← htSign sk (hmsgPos hmsgDig) forsRoot
      match htOpt with
      | none => pure false
      | some htSig => do
          let v ← verifyTrace m pk (encodeSig ⟨r, powCtr, forsSig, htSig⟩)
          pure v.output.isSome

theorem specHonest_bind_success {α : Type} (sk : SecretKey) (m : Message)
    (k : Bool → OracleComp HashSpec α) :
    (specHonest sk m >>= fun res => k res.success) = (specHonestOk sk m >>= k) := by
  unfold specHonest specHonestOk keygenTrace signTrace
  simp only [bind_assoc, pure_bind]
  refine congrArg (keygenCore sk >>= ·) (funext fun pk => ?_)
  refine congrArg (hashR sk m >>= ·) (funext fun r => ?_)
  refine congrArg (powGrind m r >>= ·) (funext fun pw => ?_)
  rcases pw with ⟨powOpt, powTrials⟩
  cases powOpt with
  | none => simp
  | some p =>
      rcases p with ⟨powCtr, hmsgDig⟩
      simp only [bind_assoc]
      refine congrArg (forsSign (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) sk >>= ·)
        (funext fun fr => ?_)
      rcases fr with ⟨forsRoot, forsSig⟩
      refine congrArg (htSign sk (hmsgPos hmsgDig) forsRoot >>= ·) (funext fun ht => ?_)
      rcases ht with ⟨htOpt, htComp⟩
      cases htOpt with
      | none => simp
      | some htSig => simp

/-- Opaque inductive wrapper around `r ∈ support ((simulateQ HashSpec.randomOracle c).run σ)`
so `whnf`, `isDefEq`, and linters never unfold `support`/`simulateQ`/`forsTree`/`xmssTree`. -/
structure InSupport {α : Type} (c : OracleComp HashSpec α) (σ : QueryCache HashSpec)
    (r : α × QueryCache HashSpec) : Prop where
  mem : r ∈ support ((simulateQ HashSpec.randomOracle c).run σ)

theorem probEvent_bind_inSupport {α β : Type} (c : OracleComp HashSpec α)
    (σ : QueryCache HashSpec) (my : α × QueryCache HashSpec → ProbComp β)
    (q : β → Prop) [DecidablePred q] (B : ℝ≥0∞)
    (h : ∀ r, InSupport c σ r → Pr[q | my r] ≤ B) :
    Pr[q | (simulateQ HashSpec.randomOracle c).run σ >>= my] ≤ B :=
  probEvent_bind_le _ _ _ _ fun r hr => h r ⟨hr⟩

theorem CacheInv.preserve_inSupport {α : Type} {c : OracleComp HashSpec α}
    {sk : SecretKey} {ms : List Message} {U : Finset WotsInst}
    {σ σ' : QueryCache HashSpec} {x : α}
    (hinv : CacheInv sk ms U σ) (hmem : InSupport c σ (x, σ'))
    (hpow : ∀ m ∈ ms, ∀ r k, k < T_POW → AvoidsQuery (powInp m r k) c)
    (hwots : ∀ inst ∈ U, ∀ mr k, k < T_WOTS → AvoidsQuery (wotsInp inst mr k) c) :
    CacheInv sk ms U σ' :=
  hinv.preserve hmem.mem hpow hwots

theorem replay_fst_inSupport {α β : Type}
    {c : OracleComp HashSpec (α × β)} {c' : OracleComp HashSpec α}
    (hfst : Prod.fst <$> c = c')
    {σ₁ σ₂ : QueryCache HashSpec} {x : α} {y : β}
    (hmem : InSupport c σ₁ ((x, y), σ₂))
    {σ' : QueryCache HashSpec} (hext : CacheExtends σ₂ σ') :
    (simulateQ HashSpec.randomOracle c').run σ' = pure (x, σ') :=
  simulateQ_randomOracle_replay_fst hfst hmem.mem hext

theorem InSupport.extends {α : Type} {c : OracleComp HashSpec α}
    {σ σ' : QueryCache HashSpec} {x : α} (h : InSupport c σ (x, σ')) :
    CacheExtends σ σ' :=
  simulateQ_randomOracle_extends c σ (x, σ') h.mem

theorem InSupport.evalWithAnswerFn {α : Type} {c : OracleComp HashSpec α}
    {σ₁ σ₂ σ₃ : QueryCache HashSpec} {x : α} (h : InSupport c σ₁ (x, σ₂))
    (hext : CacheExtends σ₂ σ₃) :
    evalWithAnswerFn (fun q => (σ₃ q).getD 0#256) c = x :=
  evalWithAnswerFn_eq_of_support_extends c h.mem hext

theorem InSupport.powGrind_some {msg : Message} {r : Bytes 17}
    {σ σ' : QueryCache HashSpec} {powCtr : Bytes 4} {dig : BitVec 256} {trials : Nat}
    (h : InSupport (powGrind msg r) σ ((some (powCtr, dig), trials), σ')) :
    σ' (qHmsg powCtr msg r) = some dig ∧ powGood dig = true :=
  powGrindLoop_support_some msg r T_POW 0 h.mem

/-- After `keygenCore`, `hashR`, `powGrind`, `forsSign`, and `htSign` all succeed on `m`,
running `verifyTrace m pk sig` deterministically accepts (`v.output = some ()`) and preserves
`CacheInv sk ms (erasePos U pos)`. -/
theorem verify_post_step
    {sk : SecretKey} {m : Message} {ms : List Message} {U : Finset WotsInst}
    {σ σ_kg σ_R σ_pow σ_f σ_ht σ_v : QueryCache HashSpec}
    {pk : PublicKey} {r : Bytes 17} {powCtr : Bytes 4} {hmsgDig : BitVec 256}
    {powTrials htComp : Nat} {forsRoot : Bytes 16} {forsSig : ForsSig} {htSig : HtSig}
    {v : TraceResult Unit}
    (hr_kg : InSupport (keygenCore sk) σ (pk, σ_kg))
    (hr_R : InSupport (hashR sk m) σ_kg (r, σ_R))
    (hp : InSupport (powGrind m r) σ_R ((some (powCtr, hmsgDig), powTrials), σ_pow))
    (hr_f : InSupport (forsSign (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) sk) σ_pow
      ((forsRoot, forsSig), σ_f))
    (hr_ht : InSupport (htSign sk (hmsgPos hmsgDig) forsRoot) σ_f ((some htSig, htComp), σ_ht))
    (hr_v : InSupport (verifyTrace m pk (encodeSig ⟨r, powCtr, forsSig, htSig⟩)) σ_ht (v, σ_v))
    (hinv_ht : CacheInv sk ms (erasePos U (hmsgPos hmsgDig)) σ_ht) :
    v.output = some () ∧ CacheInv sk ms (erasePos U (hmsgPos hmsgDig)) σ_v := by
  have hpow_cached := hp.powGrind_some
  have hext_R : CacheExtends σ_kg σ_R := hr_R.extends
  have hext_pow : CacheExtends σ_R σ_pow := hp.extends
  have hext_f : CacheExtends σ_pow σ_f := hr_f.extends
  have hext_ht : CacheExtends σ_f σ_ht := hr_ht.extends
  have hext_v : CacheExtends σ_ht σ_v := hr_v.extends
  have hext_kg_v : CacheExtends σ_kg σ_v :=
    (((hext_R.trans hext_pow).trans hext_f).trans hext_ht).trans hext_v
  have hin : (⟨r, powCtr, forsSig, htSig⟩ : ParsedSig).InRange := by
    let H : Hash := fun q => (σ_v q).getD 0#256
    have hR_H : evalWithAnswerFn H (hashR sk m) = r :=
      hr_R.evalWithAnswerFn (((hext_pow.trans hext_f).trans hext_ht).trans hext_v)
    have hpow_H : evalWithAnswerFn H (powGrind m r) = (some (powCtr, hmsgDig), powTrials) :=
      hp.evalWithAnswerFn ((hext_f.trans hext_ht).trans hext_v)
    exact ⟨eval_powGrind_ctr_lt H m r powCtr hmsgDig (by rw [hpow_H]), hR_H ▸ hashR_lt H sk m⟩
  have hv_some : v.output = some () := by
    let H : Hash := fun q => (σ_v q).getD 0#256
    have hpk_H : evalWithAnswerFn H (keygenCore sk) = pk := hr_kg.evalWithAnswerFn hext_kg_v
    have hR_H : evalWithAnswerFn H (hashR sk m) = r :=
      hr_R.evalWithAnswerFn (((hext_pow.trans hext_f).trans hext_ht).trans hext_v)
    have hpow_H : evalWithAnswerFn H (powGrind m r) = (some (powCtr, hmsgDig), powTrials) :=
      hp.evalWithAnswerFn ((hext_f.trans hext_ht).trans hext_v)
    have hfors_H : evalWithAnswerFn H (forsSign (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) sk) =
        (forsRoot, forsSig) :=
      hr_f.evalWithAnswerFn (hext_ht.trans hext_v)
    have hht_H : evalWithAnswerFn H (htSign sk (hmsgPos hmsgDig) forsRoot) = (some htSig, htComp) :=
      hr_ht.evalWithAnswerFn hext_v
    have hsign_H : evalWithAnswerFn H (signTrace sk m) =
        ⟨some (encodeSig ⟨r, powCtr, forsSig, htSig⟩),
          R_COMPRESSIONS + powTrials + FORS_SIGN_COMPRESSIONS + htComp⟩ := by
      unfold signTrace
      rw [evalWithAnswerFn_bind, hR_H, evalWithAnswerFn_bind, hpow_H]
      dsimp only
      rw [evalWithAnswerFn_bind, hfors_H, evalWithAnswerFn_bind, hht_H]
      simp [evalWithAnswerFn_pure]
    have hv_H : evalWithAnswerFn H (verifyTrace m pk (encodeSig ⟨r, powCtr, forsSig, htSig⟩)) = v :=
      hr_v.evalWithAnswerFn (CacheExtends.refl σ_v)
    have hhon := verifyTrace_honest_of_sign_some H sk m (encodeSig ⟨r, powCtr, forsSig, htSig⟩)
      (by rw [hsign_H])
    rw [hpk_H, hv_H] at hhon
    exact hhon
  have hσ_ht_hmsg : σ_ht (qHmsg powCtr m r) = some hmsgDig :=
    (hext_f.trans hext_ht) _ _ hpow_cached.1
  have hcanon : ForsCanon forsSig := by
    have hfors_H := hr_f.evalWithAnswerFn (hext_ht.trans hext_v)
    have h := forsSign_canonical (fun q => (σ_v q).getD 0#256) (hmsgPos hmsgDig)
      (hmsgForsIdx hmsgDig) sk
    rw [hfors_H] at h
    exact h
  have hinv_v : CacheInv sk ms (erasePos U (hmsgPos hmsgDig)) σ_v := by
    have hr_v' := hr_v.mem
    unfold verifyTrace at hr_v'
    have hin : (⟨r, powCtr, forsSig, htSig⟩ : ParsedSig).InRange := by
      let H : Hash := fun q => (σ_v q).getD 0#256
      have hR_H : evalWithAnswerFn H (hashR sk m) = r :=
        hr_R.evalWithAnswerFn (((hext_pow.trans hext_f).trans hext_ht).trans hext_v)
      have hpow_H : evalWithAnswerFn H (powGrind m r) = (some (powCtr, hmsgDig), powTrials) :=
        hp.evalWithAnswerFn ((hext_f.trans hext_ht).trans hext_v)
      exact ⟨eval_powGrind_ctr_lt H m r powCtr hmsgDig (by rw [hpow_H]), hR_H ▸ hashR_lt H sk m⟩
    simp only [decodeSig_encodeSig_of_canon ⟨r, powCtr, forsSig, htSig⟩ hcanon hin] at hr_v'
    rw [simulateQ_bind, StateT.run_bind] at hr_v'
    have hhmsg_run :
        (simulateQ HashSpec.randomOracle (hashHmsg powCtr m r)).run σ_ht =
          pure (hmsgDig, σ_ht) := by
      unfold hashHmsg
      rw [simulateQ_spec_query, QueryImpl.withCaching_run_some _ hσ_ht_hmsg]
    rw [hhmsg_run, pure_bind] at hr_v'
    have hnotgood : (!powGood hmsgDig) = false := by rw [hpow_cached.2]; rfl
    simp only [hnotgood, Bool.false_eq_true, ↓reduceIte] at hr_v'
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr_v'
    obtain ⟨⟨fr_v, σ_fv⟩, hfv, hhtv⟩ := hr_v'
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hhtv
    obtain ⟨⟨ht_v, σ_htv⟩, hhtv', hret_v⟩ := hhtv
    have hσ_eq : σ_v = σ_htv := by
      rcases ht_v with ⟨htOpt_v, htComp_v⟩
      cases htOpt_v with
      | none =>
          change (v, σ_v) ∈ support ((simulateQ HashSpec.randomOracle
            (pure ⟨none, 1 + FORS_VERIFY_COMPRESSIONS + htComp_v⟩)).run σ_htv) at hret_v
          simp only [simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hret_v
          exact hret_v.2
      | some candPk =>
          change (v, σ_v) ∈ support ((simulateQ HashSpec.randomOracle
            (pure ⟨if candPk == pk then some () else none,
              1 + FORS_VERIFY_COMPRESSIONS + htComp_v⟩)).run σ_htv) at hret_v
          simp only [simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hret_v
          exact hret_v.2
    subst hσ_eq
    have hinv_fv : CacheInv sk ms (erasePos U (hmsgPos hmsgDig)) σ_fv :=
      hinv_ht.preserve_inSupport ⟨hfv⟩
        (fun _ _ _ _ _ => avoidsQuery_forsVerify (notForsTag_of_hmsg (queryTag_powInp _ _ _))
          (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) forsSig)
        (fun _ _ _ _ _ => avoidsQuery_forsVerify (notForsTag_of_digestC (queryTag_wotsInp _ _ _))
          (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) forsSig)
    exact hinv_fv.preserve_inSupport ⟨hhtv'⟩
      (fun _ _ _ _ _ => avoidsQuery_htVerify (notXmssTag_of_hmsg (queryTag_powInp _ _ _))
        (hmsgPos hmsgDig) fr_v htSig fun l mr c =>
          query_ne_of_tag_ne (by rw [queryTag_powInp, queryTag_qDigestC]; decide))
      (fun inst' hinst' mr k _ =>
        avoidsQuery_htVerify (notXmssTag_of_digestC (queryTag_wotsInp _ _ _))
          (hmsgPos hmsgDig) fr_v htSig fun l mr' c' => by
            have hne : inst' ≠ posInst (hmsgPos hmsgDig) l := fun heq =>
              posInst_not_mem_erasePos U (hmsgPos hmsgDig) l (heq ▸ hinst')
            exact qDigestC_ne_of_inst_ne hne mr mr' (BitVec.ofNat 24 k) c')
  exact ⟨hv_some, hinv_v⟩

/-- Core potential-function completeness theorem for any `Nodup` list of messages `ms`. -/
theorem allHonestAux_fail_le (sk : SecretKey) :
    ∀ (ms : List Message) (U : Finset WotsInst) (σ : QueryCache HashSpec),
      CacheInv sk ms U σ →
      Pr[fun p : Bool × QueryCache HashSpec => p.1 = false |
        (simulateQ HashSpec.randomOracle (allHonestAux sk ms true)).run σ] ≤
        (ms.length : ℝ≥0∞) * badProb powGood ^ T_POW +
          (U.card : ℝ≥0∞) * badProb wotsDigestGood ^ T_WOTS
  | [], U, σ, _ => by
      simp [allHonestAux]
  | m :: ms, U, σ, hinv => by
      have hnd_pair := List.nodup_cons.mp hinv.nodup
      have hm_not_mem : m ∉ ms := hnd_pair.1
      have hms_nd : ms.Nodup := hnd_pair.2
      have hinv_tail : CacheInv sk ms U σ :=
        ⟨hms_nd, fun m' hm' => hinv.powFresh m' (List.mem_cons_of_mem m hm'),
          hinv.wotsFresh, hinv.wotsWon⟩
      have hne_ms : ∀ m' ∈ ms, m' ≠ m := fun m' hm' heq => hm_not_mem (heq ▸ hm')
      unfold allHonestAux
      simp only [Bool.true_and]
      rw [specHonest_bind_success]
      unfold specHonestOk
      simp only [bind_assoc]
      -- Step 1: `keygenCore sk`
      rw [simulateQ_bind, StateT.run_bind]
      refine probEvent_bind_inSupport (keygenCore sk) σ _ _ _ fun r_kg hr_kg => ?_
      rcases r_kg with ⟨pk, σ_kg⟩
      dsimp only
      have hinv_kg_m : PowUntouched m σ_kg := fun r =>
        avoidsQuery_preserves_fresh
          (fun _ _ => avoidsQuery_keygenCore (notXmssTag_of_hmsg (queryTag_powInp _ _ _)) sk)
          (hinv.powFresh m (List.mem_cons_self ..) r) hr_kg.mem
      have hinv_kg : CacheInv sk ms U σ_kg :=
        hinv_tail.preserve_inSupport hr_kg
          (fun _ _ _ _ _ => avoidsQuery_keygenCore (notXmssTag_of_hmsg (queryTag_powInp _ _ _)) sk)
          (fun _ _ _ _ _ => avoidsQuery_keygenCore (notXmssTag_of_digestC (queryTag_wotsInp _ _ _)) sk)
      -- Step 2: `hashR sk m`
      rw [simulateQ_bind, StateT.run_bind]
      refine probEvent_bind_inSupport (hashR sk m) σ_kg _ _ _ fun r_R hr_R => ?_
      rcases r_R with ⟨r, σ_R⟩
      dsimp only
      have hinv_R_m : PowUntouched m σ_R := fun r' =>
        avoidsQuery_preserves_fresh
          (fun _ _ => avoidsQuery_hashR sk m (by rw [queryTag_powInp]; decide))
          (hinv_kg_m r') hr_R.mem
      have hinv_R : CacheInv sk ms U σ_R :=
        hinv_kg.preserve_inSupport hr_R
          (fun _ _ _ _ _ => avoidsQuery_hashR sk m (by rw [queryTag_powInp]; decide))
          (fun _ _ _ _ _ => avoidsQuery_hashR sk m (by rw [queryTag_wotsInp]; decide))
      -- Step 3: `powGrind m r`
      rw [simulateQ_bind, StateT.run_bind]
      have hfail_pow :
          Pr[fun p : (Option (Bytes 4 × BitVec 256) × Nat) × QueryCache HashSpec =>
              p.1.1.isSome = false |
            (simulateQ HashSpec.randomOracle (powGrind m r)).run σ_R] ≤
            badProb powGood ^ T_POW := by
        have hmap := powGrindLoop_map_eq_grind m r T_POW 0
        have hgrind := grind_fail
          (fun k => qHmsg (BitVec.ofNat 32 k) m r) powGood T_POW 0 σ_R
          (injOnRange_qHmsg m r) (hinv_R_m r)
        have hev :
            Pr[fun p : (Option (Bytes 4 × BitVec 256) × Nat) × QueryCache HashSpec =>
                p.1.1.isSome = false |
              (simulateQ HashSpec.randomOracle (powGrind m r)).run σ_R] =
            Pr[fun p : (Bool × Nat) × QueryCache HashSpec => p.1.1 = false |
              (simulateQ HashSpec.randomOracle
                (grind (fun k => qHmsg (BitVec.ofNat 32 k) m r) powGood T_POW 0)).run σ_R] := by
          rw [← hmap, simulateQ_map, StateT.run_map, probEvent_map]
          rfl
        rw [hev, hgrind]
      refine le_trans (probEvent_bind_split
        ((simulateQ HashSpec.randomOracle (powGrind m r)).run σ_R) _
        (fun p : (Option (Bytes 4 × BitVec 256) × Nat) × QueryCache HashSpec => p.1.1.isSome)
        (fun p : Bool × QueryCache HashSpec => p.1 = false)
        (badProb powGood ^ T_POW)
        ((ms.length : ℝ≥0∞) * badProb powGood ^ T_POW +
          (U.card : ℝ≥0∞) * badProb wotsDigestGood ^ T_WOTS)
        hfail_pow ?_) ?_
      · intro p hp_raw hsome
        rcases p with ⟨⟨powOpt, powTrials⟩, σ_pow⟩
        cases powOpt with
        | none => simp at hsome
        | some pw =>
            rcases pw with ⟨powCtr, hmsgDig⟩
            dsimp only
            have hp : InSupport (powGrind m r) σ_R ((some (powCtr, hmsgDig), powTrials), σ_pow) :=
              ⟨hp_raw⟩
            have hinv_pow : CacheInv sk ms U σ_pow :=
              hinv_R.preserve_inSupport hp
                (fun m' hm' _ _ _ => avoidsQuery_powGrind_of_msg_ne (hne_ms m' hm'))
                (fun _ _ _ _ _ => avoidsQuery_powGrind_of_tag m r (by rw [queryTag_wotsInp]; decide))
            -- Step 4: `forsSign`
            simp only [bind_assoc]
            rw [simulateQ_bind, StateT.run_bind]
            refine probEvent_bind_inSupport
              (forsSign (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) sk) σ_pow _ _ _ fun r_f hr_f => ?_
            rcases r_f with ⟨⟨forsRoot, forsSig⟩, σ_f⟩
            dsimp only
            have hinv_f : CacheInv sk ms U σ_f :=
              hinv_pow.preserve_inSupport hr_f
                (fun _ _ _ _ _ => avoidsQuery_forsSign (notForsTag_of_hmsg (queryTag_powInp _ _ _))
                  (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) sk)
                (fun _ _ _ _ _ => avoidsQuery_forsSign (notForsTag_of_digestC (queryTag_wotsInp _ _ _))
                  (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) sk)
            have hrep_fors : ∀ σ', CacheExtends σ_f σ' →
                (simulateQ HashSpec.randomOracle (forsRootPure (hmsgPos hmsgDig) sk)).run σ' =
                  pure (forsRoot, σ') :=
              fun σ' h' => replay_fst_inSupport
                (forsSign_fst_eq_pure (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) sk) hr_f h'
            -- Step 5: 5-layer `htSign`
            rw [simulateQ_bind, StateT.run_bind]
            refine htSign_potential_step sk ms (hmsgPos hmsgDig) forsRoot U σ_f _ _
              ((ms.length : ℝ≥0∞) * badProb powGood ^ T_POW) hinv_f hrep_fors ?_
            intro htSig htComp σ_ht hr_ht _ hinv_ht
            -- Step 6: `verifyTrace` via `verify_post_step` + IH
            dsimp only
            simp only [bind_assoc]
            rw [simulateQ_bind, StateT.run_bind]
            refine probEvent_bind_inSupport
              (verifyTrace m pk (encodeSig ⟨r, powCtr, forsSig, htSig⟩)) σ_ht _ _ _ fun r_v hr_v => ?_
            rcases r_v with ⟨v, σ_v⟩
            dsimp only
            have ⟨hv_some, hinv_v⟩ :=
              verify_post_step hr_kg hr_R hp hr_f ⟨hr_ht⟩ hr_v hinv_ht
            simp only [pure_bind, hv_some, Option.isSome_some]
            exact allHonestAux_fail_le sk ms (erasePos U (hmsgPos hmsgDig)) σ_v hinv_v
      · rw [List.length_cons]
        push_cast
        ring_nf
        exact le_rfl

/-- **Wave 2 completeness for `specEveryMessageSucceeds` over all `2^256` messages.** -/
theorem specEveryMessageSucceeds_completeness (sk : SecretKey) :
    1 - FAILURE ≤ Pr[= true | withRandomOracle (specEveryMessageSucceeds sk)] := by
  rw [specEveryMessageSucceeds_eq_allHonestAux]
  apply probOutput_true_ge_of_false_le
  unfold withRandomOracle StateT.run'
  change Pr[= false | Prod.fst <$>
      (simulateQ HashSpec.randomOracle
        (allHonestAux sk (Finset.univ : Finset Message).toList true)).run ∅] ≤ FAILURE
  rw [probOutput_fst_map_eq_probEvent]
  have hinv0 := CacheInv.empty sk (Finset.univ : Finset Message).toList (Finset.nodup_toList _)
  have hfail := allHonestAux_fail_le sk (Finset.univ : Finset Message).toList Finset.univ ∅ hinv0
  have hlen : ((Finset.univ : Finset Message).toList.length : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (256 : ℕ) := by
    rw [Finset.length_toList, Finset.card_univ]
    have hcard : Fintype.card Message = 2 ^ 256 := by simp [Message, Bytes]
    rw [hcard]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hcardU : ((Finset.univ : Finset WotsInst).card : ℝ≥0∞) = (WOTS_INST_COUNT : ℝ≥0∞) := by
    rw [Finset.card_univ, card_wotsInst]
  rw [hlen, hcardU] at hfail
  exact hfail.trans (wave2_joint_cutoff_ennreal badProb_powGood_le_ofReal badProb_wotsDigestGood_le_ofReal)

end ShrincsGolfCandidate.W2.Prob

import ShrincsGolfCandidate.W3.Spec.CporsHonest
import ShrincsGolfCandidate.W3.Prob.Avoids
import ShrincsGolfCandidate.W3.Prob.Cutoff
import ShrincsGolfCandidate.W3.Prob.Rates
import ShrincsGolfCandidate.W3.Prob.RatesCp

/-!
# Wave 3 Completeness Over All `2^256` Messages via Potential-Function Cache Invariant

Proves:
`specEveryMessageSucceeds_completeness_of` (parameterized by deterministic honest-verification
soundness and the `cpAccept` tail rate `badProb cpAccept ≤ ofReal (1 - 1/205400)`), which
instantiates directly to:
`specEveryMessageSucceeds_completeness : ∀ sk, 1 - FAILURE ≤ Pr[= true | withRandomOracle (specEveryMessageSucceeds sk)]`.
-/

namespace ShrincsGolfCandidate.W3.Prob
open OracleComp OracleSpec ShrincsGolf OracleComp.EvalDist ShrincsGolfCandidate.W3.Spec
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

/-- The `2^43 + 2^34 + 2^25 + 2^16 + 2^8` WOTS+C keypair instances across all 5 hypertree layers. -/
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

/-- WOTS+C instance visited at layer `l` for hypertree leaf position `pos : BitVec 43`. -/
def posInst (pos : BitVec 43) (l : Fin 5) : WotsInst :=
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
  | ⟨⟨0, _⟩, tr, lf⟩ => cpRootPure (BitVec.ofNat 43 (tr.val * 2 ^ 9 + lf.val)) sk
  | ⟨⟨1, _⟩, tr, lf⟩ => xmssTreeRoot (0 : Fin 5) (tr.val * 2 ^ 9 + lf.val) sk 9 0
  | ⟨⟨2, _⟩, tr, lf⟩ => xmssTreeRoot (1 : Fin 5) (tr.val * 2 ^ 9 + lf.val) sk 9 0
  | ⟨⟨3, _⟩, tr, lf⟩ => xmssTreeRoot (2 : Fin 5) (tr.val * 2 ^ 8 + lf.val) sk 9 0
  | ⟨⟨4, _⟩, tr, lf⟩ => xmssTreeRoot (3 : Fin 5) (tr.val * 2 ^ 8 + lf.val) sk 8 0

theorem instMsgRoot_posInst_0 (sk : SecretKey) (pos : BitVec 43) :
    instMsgRoot sk (posInst pos 0) = cpRootPure pos sk := by
  dsimp only [instMsgRoot, posInst]
  refine congrArg (fun p => cpRootPure p sk) ?_
  apply BitVec.eq_of_toNat_eq
  have hlt := pos.isLt
  have heq : layerTreeIdx pos 0 * 2 ^ 9 + layerLeafIdx pos 0 = pos.toNat := by
    simp only [layerTreeIdx, layerLeafIdx, layerPos, layerPosShift, layerHeight,
      Nat.pow_zero, Nat.div_one]
    omega
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem instMsgRoot_posInst_1 (sk : SecretKey) (pos : BitVec 43) :
    instMsgRoot sk (posInst pos 1) = xmssTreeRoot 0 (layerTreeIdx pos 0) sk 9 0 := by
  dsimp only [instMsgRoot, posInst]
  refine congrArg (fun t => xmssTreeRoot 0 t sk 9 0) ?_
  simp only [layerTreeIdx, layerLeafIdx, layerPos, layerPosShift, layerHeight,
    Nat.pow_zero, Nat.div_one]
  omega

theorem instMsgRoot_posInst_2 (sk : SecretKey) (pos : BitVec 43) :
    instMsgRoot sk (posInst pos 2) = xmssTreeRoot 1 (layerTreeIdx pos 1) sk 9 0 := by
  dsimp only [instMsgRoot, posInst]
  refine congrArg (fun t => xmssTreeRoot 1 t sk 9 0) ?_
  simp only [layerTreeIdx, layerLeafIdx, layerPos, layerPosShift, layerHeight,
    Nat.div_div_eq_div_mul]
  have h18 : 2 ^ 9 * 2 ^ 9 = 2 ^ 18 := by norm_num
  rw [h18]
  omega

theorem instMsgRoot_posInst_3 (sk : SecretKey) (pos : BitVec 43) :
    instMsgRoot sk (posInst pos 3) = xmssTreeRoot 2 (layerTreeIdx pos 2) sk 9 0 := by
  dsimp only [instMsgRoot, posInst]
  refine congrArg (fun t => xmssTreeRoot 2 t sk 9 0) ?_
  simp only [layerTreeIdx, layerLeafIdx, layerPos, layerPosShift, layerHeight,
    Nat.div_div_eq_div_mul]
  have h27 : 2 ^ 18 * 2 ^ 9 = 2 ^ 27 := by norm_num
  rw [h27]
  omega

theorem instMsgRoot_posInst_4 (sk : SecretKey) (pos : BitVec 43) :
    instMsgRoot sk (posInst pos 4) = xmssTreeRoot 3 (layerTreeIdx pos 3) sk 8 0 := by
  dsimp only [instMsgRoot, posInst]
  refine congrArg (fun t => xmssTreeRoot 3 t sk 8 0) ?_
  simp only [layerTreeIdx, layerLeafIdx, layerPos, layerPosShift, layerHeight,
    Nat.div_div_eq_div_mul]
  have h35 : 2 ^ 27 * 2 ^ 8 = 2 ^ 35 := by norm_num
  rw [h35]
  omega

/-! ### 3. Potential-function cache invariant `CacheInv` -/

def hmsgInp (msg : Message) (rlo : Bytes 16) (rhi : BitVec 4) (k : ℕ) : Query :=
  qHmsg rlo (rhcOf rhi k) msg

def wotsInp (inst : WotsInst) (msgRoot : Bytes 16) (k : ℕ) : Query :=
  qDigestC (layerByte inst.1) (addr48 inst.2.1.val) (addr16 inst.2.2.val) msgRoot (BitVec.ofNat 24 k)

theorem queryTag_hmsgInp (msg : Message) (rlo : Bytes 16) (rhi : BitVec 4) (k : ℕ) :
    queryTag (hmsgInp msg rlo rhi k) = TAG_HMSG :=
  queryTag_qHmsg _ _ _

theorem queryTag_wotsInp (inst : WotsInst) (msgRoot : Bytes 16) (k : ℕ) :
    queryTag (wotsInp inst msgRoot k) = TAG_DIGESTC :=
  queryTag_qDigestC _ _ _ _ _

def HmsgUntouched (m : Message) (σ : QueryCache HashSpec) : Prop :=
  ∀ (rlo : Bytes 16) (rhi : BitVec 4), Fresh (hmsgInp m rlo rhi) T_CPORS 0 σ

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
  hmsgFresh : ∀ m ∈ ms, HmsgUntouched m σ
  wotsFresh : ∀ inst ∈ U, InstUntouched inst σ
  wotsWon : ∀ inst, inst ∉ U → InstCachedWin sk inst σ

theorem CacheInv.preserve {α : Type} {c : OracleComp HashSpec α}
    {sk : SecretKey} {ms : List Message} {U : Finset WotsInst}
    {σ σ' : QueryCache HashSpec} {x : α}
    (hinv : CacheInv sk ms U σ)
    (hmem : (x, σ') ∈ support ((simulateQ HashSpec.randomOracle c).run σ))
    (hhmsg : ∀ m ∈ ms, ∀ rlo rhi k, k < T_CPORS → AvoidsQuery (hmsgInp m rlo rhi k) c)
    (hwots : ∀ inst ∈ U, ∀ mr k, k < T_WOTS → AvoidsQuery (wotsInp inst mr k) c) :
    CacheInv sk ms U σ' := by
  have hext : CacheExtends σ σ' := simulateQ_randomOracle_extends c σ (x, σ') hmem
  refine ⟨hinv.nodup, ?_, ?_, ?_⟩
  · intro m hm rlo rhi
    exact avoidsQuery_preserves_fresh (fun k hk => by simpa using hhmsg m hm rlo rhi k hk)
      (hinv.hmsgFresh m hm rlo rhi) hmem
  · intro inst hinst mr
    exact avoidsQuery_preserves_fresh (fun k hk => by simpa using hwots inst hinst mr k hk)
      (hinv.wotsFresh inst hinst mr) hmem
  · intro inst hni
    exact (hinv.wotsWon inst hni).extends hext

theorem CacheInv.empty (sk : SecretKey) (ms : List Message) (hnd : ms.Nodup) :
    CacheInv sk ms Finset.univ ∅ := by
  refine ⟨hnd, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _; rfl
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
      · intro m _ rlo rhi k _
        exact avoidsQuery_xmssTree (notXmssTag_of_hmsg (queryTag_hmsgInp m rlo rhi k))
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
              · intro m hm rlo rhi
                exact avoidsQuery_preserves_fresh
                  (fun k _ => avoidsQuery_wotsGrind_of_tag l treeIdx leafIdx msgRoot
                    (by rw [queryTag_hmsgInp]; decide))
                  (hinv.hmsgFresh m hm rlo rhi) hp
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

def erasePos (U : Finset WotsInst) (pos : BitVec 43) : Finset WotsInst :=
  ((((U.erase (posInst pos 0)).erase (posInst pos 1)).erase (posInst pos 2)).erase
    (posInst pos 3)).erase (posInst pos 4)

theorem posInst_not_mem_erasePos (U : Finset WotsInst) (pos : BitVec 43) (l : Fin 5) :
    posInst pos l ∉ erasePos U pos := by
  unfold erasePos
  fin_cases l <;> simp

theorem htSign_potential_step {β : Type}
    (sk : SecretKey) (ms : List Message) (pos : BitVec 43) (cpRoot : Bytes 16)
    (U : Finset WotsInst) (σ : QueryCache HashSpec)
    (cont : (Option HtSig × Nat) × QueryCache HashSpec → ProbComp β)
    (bad : β → Prop) [DecidablePred bad] (B : ℝ≥0∞)
    (hinv : CacheInv sk ms U σ)
    (hcp : ∀ σ', CacheExtends σ σ' →
      (simulateQ HashSpec.randomOracle (cpRootPure pos sk)).run σ' = pure (cpRoot, σ'))
    (hcont : ∀ (htSig : HtSig) (c : Nat) (σ' : QueryCache HashSpec),
      ((some htSig, c), σ') ∈
        support ((simulateQ HashSpec.randomOracle (htSign sk pos cpRoot)).run σ) →
      CacheExtends σ σ' →
      CacheInv sk ms (erasePos U pos) σ' →
      Pr[bad | cont ((some htSig, c), σ')] ≤
        B + ((erasePos U pos).card : ℝ≥0∞) * badProb wotsDigestGood ^ T_WOTS) :
    Pr[bad | (simulateQ HashSpec.randomOracle (htSign sk pos cpRoot)).run σ >>= cont] ≤
      B + (U.card : ℝ≥0∞) * badProb wotsDigestGood ^ T_WOTS := by
  unfold htSign
  rw [simulateQ_bind, StateT.run_bind, bind_assoc]
  refine htLayerSign_potential_step sk ms 0 9
    (layerTreeIdx pos 0) (layerLeafIdx pos 0) (layerTreeIdx_lt pos 0) (layerLeafIdx_lt pos 0)
    cpRoot U σ _ bad B hinv
    (fun σ' h' => by
      have hEq : instMsgRoot sk (posInst pos 0) = _ := instMsgRoot_posInst_0 sk pos
      exact (congrArg (fun c => (simulateQ HashSpec.randomOracle c).run σ') hEq).trans (hcp σ' h')) ?_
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
  refine htLayerSign_potential_step sk ms 3 8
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
      support ((simulateQ HashSpec.randomOracle (htSign sk pos cpRoot)).run σ) := by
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
  let (rlo, rhi) ← hashR sk m
  let (gOpt, _) ← hmsgGrind m rlo rhi
  match gOpt with
  | none => pure false
  | some (ctr, hmsgDig) => do
      let (cpRoot, cpSig) ← cpSign (hmsgPos hmsgDig) (cpSorted hmsgDig) sk
      let (htOpt, _) ← htSign sk (hmsgPos hmsgDig) cpRoot
      match htOpt with
      | none => pure false
      | some htSig => do
          let v ← verifyTrace m pk (encodeSig ⟨rlo, cpSig, htSig, rhcOf rhi ctr⟩)
          pure v.output.isSome

theorem specHonest_bind_success {α : Type} (sk : SecretKey) (m : Message)
    (k : Bool → OracleComp HashSpec α) :
    (specHonest sk m >>= fun res => k res.success) = (specHonestOk sk m >>= k) := by
  unfold specHonest specHonestOk keygenTrace signTrace
  simp only [bind_assoc, pure_bind]
  refine congrArg (keygenCore sk >>= ·) (funext fun pk => ?_)
  refine congrArg (hashR sk m >>= ·) (funext fun r => ?_)
  rcases r with ⟨rlo, rhi⟩
  refine congrArg (hmsgGrind m rlo rhi >>= ·) (funext fun pw => ?_)
  rcases pw with ⟨gOpt, cpTrials⟩
  cases gOpt with
  | none => simp
  | some p =>
      rcases p with ⟨ctr, hmsgDig⟩
      simp only [bind_assoc]
      refine congrArg (cpSign (hmsgPos hmsgDig) (cpSorted hmsgDig) sk >>= ·)
        (funext fun fr => ?_)
      rcases fr with ⟨cpRoot, cpSig⟩
      refine congrArg (htSign sk (hmsgPos hmsgDig) cpRoot >>= ·) (funext fun ht => ?_)
      rcases ht with ⟨htOpt, htComp⟩
      cases htOpt with
      | none => simp
      | some htSig => simp

/-- Opaque inductive wrapper around `r ∈ support ((simulateQ HashSpec.randomOracle c).run σ)`
so `whnf`, `isDefEq`, and linters never unfold `support`/`simulateQ`/`cpTree`/`xmssTree`. -/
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
    (hhmsg : ∀ m ∈ ms, ∀ rlo rhi k, k < T_CPORS → AvoidsQuery (hmsgInp m rlo rhi k) c)
    (hwots : ∀ inst ∈ U, ∀ mr k, k < T_WOTS → AvoidsQuery (wotsInp inst mr k) c) :
    CacheInv sk ms U σ' :=
  hinv.preserve hmem.mem hhmsg hwots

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

theorem InSupport.hmsgGrind_some {msg : Message} {rlo : Bytes 16} {rhi : BitVec 4}
    {σ σ' : QueryCache HashSpec} {ctr : ℕ} {dig : BitVec 256} {trials : ℕ}
    (h : InSupport (hmsgGrind msg rlo rhi) σ ((some (ctr, dig), trials), σ')) :
    σ' (qHmsg rlo (rhcOf rhi ctr) msg) = some dig ∧ cpAccept dig = true :=
  hmsgGrindLoop_support_some msg rlo rhi T_CPORS 0 h.mem

/-- Deterministic honest-verification soundness contract supplied by `W3.Spec.CporsHonest`. -/
abbrev HonestVerifyContract : Prop :=
  ∀ (H : Hash) (sk : SecretKey) (msg : Message) (sig : Bytes SIG_BYTES),
    (evalWithAnswerFn H (signTrace sk msg)).output = some sig →
    (evalWithAnswerFn H (verifyTrace msg (evalWithAnswerFn H (keygenCore sk)) sig)).output = some ()

/-- After `keygenCore`, `hashR`, `hmsgGrind`, `cpSign`, and `htSign` all succeed on `m`,
running `verifyTrace m pk sig` deterministically accepts (`v.output = some ()`) and preserves
`CacheInv sk ms (erasePos U pos)`. -/
theorem verify_post_step
    (hhon : HonestVerifyContract)
    {sk : SecretKey} {m : Message} {ms : List Message} {U : Finset WotsInst}
    {σ σ_kg σ_R σ_cp σ_f σ_ht σ_v : QueryCache HashSpec}
    {pk : PublicKey} {rlo : Bytes 16} {rhi : BitVec 4} {ctr : Nat} {hmsgDig : BitVec 256}
    {cpTrials htComp : Nat} {cpRoot : Bytes 16} {cpSig : CpSig} {htSig : HtSig}
    {v : TraceResult Unit}
    (hr_kg : InSupport (keygenCore sk) σ (pk, σ_kg))
    (hr_R : InSupport (hashR sk m) σ_kg ((rlo, rhi), σ_R))
    (hp : InSupport (hmsgGrind m rlo rhi) σ_R ((some (ctr, hmsgDig), cpTrials), σ_cp))
    (hr_f : InSupport (cpSign (hmsgPos hmsgDig) (cpSorted hmsgDig) sk) σ_cp
      ((cpRoot, cpSig), σ_f))
    (hr_ht : InSupport (htSign sk (hmsgPos hmsgDig) cpRoot) σ_f ((some htSig, htComp), σ_ht))
    (hr_v : InSupport (verifyTrace m pk (encodeSig ⟨rlo, cpSig, htSig, rhcOf rhi ctr⟩)) σ_ht (v, σ_v))
    (hinv_ht : CacheInv sk ms (erasePos U (hmsgPos hmsgDig)) σ_ht) :
    v.output = some () ∧ CacheInv sk ms (erasePos U (hmsgPos hmsgDig)) σ_v := by
  have hcp_cached := hp.hmsgGrind_some
  have hext_R : CacheExtends σ_kg σ_R := hr_R.extends
  have hext_cp : CacheExtends σ_R σ_cp := hp.extends
  have hext_f : CacheExtends σ_cp σ_f := hr_f.extends
  have hext_ht : CacheExtends σ_f σ_ht := hr_ht.extends
  have hext_v : CacheExtends σ_ht σ_v := hr_v.extends
  have hext_kg_v : CacheExtends σ_kg σ_v :=
    (((hext_R.trans hext_cp).trans hext_f).trans hext_ht).trans hext_v
  have hv_some : v.output = some () := by
    let H : Hash := fun q => (σ_v q).getD 0#256
    have hpk_H : evalWithAnswerFn H (keygenCore sk) = pk := hr_kg.evalWithAnswerFn hext_kg_v
    have hR_H : evalWithAnswerFn H (hashR sk m) = (rlo, rhi) :=
      hr_R.evalWithAnswerFn (((hext_cp.trans hext_f).trans hext_ht).trans hext_v)
    have hcp_H : evalWithAnswerFn H (hmsgGrind m rlo rhi) = (some (ctr, hmsgDig), cpTrials) :=
      hp.evalWithAnswerFn ((hext_f.trans hext_ht).trans hext_v)
    have hcpSign_H : evalWithAnswerFn H (cpSign (hmsgPos hmsgDig) (cpSorted hmsgDig) sk) =
        (cpRoot, cpSig) :=
      hr_f.evalWithAnswerFn (hext_ht.trans hext_v)
    have hht_H : evalWithAnswerFn H (htSign sk (hmsgPos hmsgDig) cpRoot) = (some htSig, htComp) :=
      hr_ht.evalWithAnswerFn hext_v
    have hsign_H : evalWithAnswerFn H (signTrace sk m) =
        ⟨some (encodeSig ⟨rlo, cpSig, htSig, rhcOf rhi ctr⟩),
          R_COMPRESSIONS + cpTrials + CP_SIGN_COMPRESSIONS + htComp⟩ := by
      unfold signTrace
      rw [evalWithAnswerFn_bind, hR_H, evalWithAnswerFn_bind, hcp_H]
      dsimp only
      rw [evalWithAnswerFn_bind, hcpSign_H, evalWithAnswerFn_bind, hht_H]
      simp [evalWithAnswerFn_pure]
    have hv_H : evalWithAnswerFn H (verifyTrace m pk (encodeSig ⟨rlo, cpSig, htSig, rhcOf rhi ctr⟩)) = v :=
      hr_v.evalWithAnswerFn (CacheExtends.refl σ_v)
    have hres := hhon H sk m (encodeSig ⟨rlo, cpSig, htSig, rhcOf rhi ctr⟩) (by rw [hsign_H])
    rw [hpk_H, hv_H] at hres
    exact hres
  have hσ_ht_hmsg : σ_ht (qHmsg rlo (rhcOf rhi ctr) m) = some hmsgDig :=
    (hext_f.trans hext_ht) _ _ hcp_cached.1
  have hinv_v : CacheInv sk ms (erasePos U (hmsgPos hmsgDig)) σ_v := by
    have hr_v' := hr_v.mem
    unfold verifyTrace at hr_v'
    simp only [decodeSig_encodeSig] at hr_v'
    rw [simulateQ_bind, StateT.run_bind] at hr_v'
    have hhmsg_run :
        (simulateQ HashSpec.randomOracle (hashHmsg rlo (rhcOf rhi ctr) m)).run σ_ht =
          pure (hmsgDig, σ_ht) := by
      unfold hashHmsg
      rw [simulateQ_spec_query, QueryImpl.withCaching_run_some _ hσ_ht_hmsg]
    rw [hhmsg_run, pure_bind] at hr_v'
    cases hcan : cpCanonical hmsgDig cpSig with
    | false =>
        simp only [hcan, Bool.not_false, ↓reduceIte, simulateQ_pure, StateT.run_pure,
          support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hr_v'
        have hnone : v.output = none := by rw [hr_v'.1]
        rw [hv_some] at hnone
        exact absurd hnone (by decide)
    | true =>
        simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr_v'
        rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr_v'
        obtain ⟨⟨fr_v, σ_fv⟩, hfv, hhtv⟩ := hr_v'
        rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hhtv
        obtain ⟨⟨ht_v, σ_htv⟩, hhtv', hret_v⟩ := hhtv
        have hσ_eq : σ_v = σ_htv := by
          rcases ht_v with ⟨htOpt_v, htComp_v⟩
          cases htOpt_v with
          | none =>
              change (v, σ_v) ∈ support ((simulateQ HashSpec.randomOracle
                (pure ⟨none, 1 + cpVerifyCompressions (cpSorted hmsgDig) + htComp_v⟩)).run σ_htv) at hret_v
              simp only [simulateQ_pure, StateT.run_pure, support_pure,
                Set.mem_singleton_iff, Prod.mk.injEq] at hret_v
              exact hret_v.2
          | some candPk =>
              change (v, σ_v) ∈ support ((simulateQ HashSpec.randomOracle
                (pure ⟨if candPk == pk then some () else none,
                  1 + cpVerifyCompressions (cpSorted hmsgDig) + htComp_v⟩)).run σ_htv) at hret_v
              simp only [simulateQ_pure, StateT.run_pure, support_pure,
                Set.mem_singleton_iff, Prod.mk.injEq] at hret_v
              exact hret_v.2
        subst hσ_eq
        have hinv_fv : CacheInv sk ms (erasePos U (hmsgPos hmsgDig)) σ_fv :=
          hinv_ht.preserve_inSupport ⟨hfv⟩
            (fun _ _ _ _ _ _ => avoidsQuery_cpVerify (notCpTag_of_hmsg (queryTag_hmsgInp _ _ _ _))
              (hmsgPos hmsgDig) (cpSorted hmsgDig) cpSig)
            (fun _ _ _ _ _ => avoidsQuery_cpVerify (notCpTag_of_digestC (queryTag_wotsInp _ _ _))
              (hmsgPos hmsgDig) (cpSorted hmsgDig) cpSig)
        exact hinv_fv.preserve_inSupport ⟨hhtv'⟩
          (fun _ _ _ _ _ _ => avoidsQuery_htVerify (notXmssTag_of_hmsg (queryTag_hmsgInp _ _ _ _))
            (hmsgPos hmsgDig) fr_v htSig fun l mr c =>
              query_ne_of_tag_ne (by rw [queryTag_hmsgInp, queryTag_qDigestC]; decide))
          (fun inst' hinst' mr k _ =>
            avoidsQuery_htVerify (notXmssTag_of_digestC (queryTag_wotsInp _ _ _))
              (hmsgPos hmsgDig) fr_v htSig fun l mr' c' => by
                have hne : inst' ≠ posInst (hmsgPos hmsgDig) l := fun heq =>
                  posInst_not_mem_erasePos U (hmsgPos hmsgDig) l (heq ▸ hinst')
                exact qDigestC_ne_of_inst_ne hne mr mr' (BitVec.ofNat 24 k) c')
  exact ⟨hv_some, hinv_v⟩

/-- Core potential-function completeness theorem for any `Nodup` list of messages `ms`. -/
theorem allHonestAux_fail_le (hhon : HonestVerifyContract) (sk : SecretKey) :
    ∀ (ms : List Message) (U : Finset WotsInst) (σ : QueryCache HashSpec),
      CacheInv sk ms U σ →
      Pr[fun p : Bool × QueryCache HashSpec => p.1 = false |
        (simulateQ HashSpec.randomOracle (allHonestAux sk ms true)).run σ] ≤
        (ms.length : ℝ≥0∞) * badProb cpAccept ^ T_CPORS +
          (U.card : ℝ≥0∞) * badProb wotsDigestGood ^ T_WOTS
  | [], U, σ, _ => by
      simp [allHonestAux]
  | m :: ms, U, σ, hinv => by
      have hnd_pair := List.nodup_cons.mp hinv.nodup
      have hm_not_mem : m ∉ ms := hnd_pair.1
      have hms_nd : ms.Nodup := hnd_pair.2
      have hinv_tail : CacheInv sk ms U σ :=
        ⟨hms_nd, fun m' hm' => hinv.hmsgFresh m' (List.mem_cons_of_mem m hm'),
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
      have hinv_kg_m : HmsgUntouched m σ_kg := fun rlo rhi =>
        avoidsQuery_preserves_fresh
          (fun _ _ => avoidsQuery_keygenCore (notXmssTag_of_hmsg (queryTag_hmsgInp _ _ _ _)) sk)
          (hinv.hmsgFresh m (List.mem_cons_self ..) rlo rhi) hr_kg.mem
      have hinv_kg : CacheInv sk ms U σ_kg :=
        hinv_tail.preserve_inSupport hr_kg
          (fun _ _ _ _ _ _ => avoidsQuery_keygenCore (notXmssTag_of_hmsg (queryTag_hmsgInp _ _ _ _)) sk)
          (fun _ _ _ _ _ => avoidsQuery_keygenCore (notXmssTag_of_digestC (queryTag_wotsInp _ _ _)) sk)
      -- Step 2: `hashR sk m`
      rw [simulateQ_bind, StateT.run_bind]
      refine probEvent_bind_inSupport (hashR sk m) σ_kg _ _ _ fun r_R hr_R => ?_
      rcases r_R with ⟨⟨rlo, rhi⟩, σ_R⟩
      dsimp only
      have hinv_R_m : HmsgUntouched m σ_R := fun rlo' rhi' =>
        avoidsQuery_preserves_fresh
          (fun _ _ => avoidsQuery_hashR sk m (by rw [queryTag_hmsgInp]; decide))
          (hinv_kg_m rlo' rhi') hr_R.mem
      have hinv_R : CacheInv sk ms U σ_R :=
        hinv_kg.preserve_inSupport hr_R
          (fun _ _ _ _ _ _ => avoidsQuery_hashR sk m (by rw [queryTag_hmsgInp]; decide))
          (fun _ _ _ _ _ => avoidsQuery_hashR sk m (by rw [queryTag_wotsInp]; decide))
      -- Step 3: `hmsgGrind m rlo rhi`
      rw [simulateQ_bind, StateT.run_bind]
      have hfail_cp :
          Pr[fun p : (Option (Nat × BitVec 256) × Nat) × QueryCache HashSpec =>
              p.1.1.isSome = false |
            (simulateQ HashSpec.randomOracle (hmsgGrind m rlo rhi)).run σ_R] ≤
            badProb cpAccept ^ T_CPORS := by
        have hmap := hmsgGrindLoop_map_eq_grind m rlo rhi T_CPORS 0
        have hgrind := grind_fail
          (fun k => qHmsg rlo (rhcOf rhi k) m) cpAccept T_CPORS 0 σ_R
          (injOnRange_qHmsg m rlo rhi) (hinv_R_m rlo rhi)
        have hev :
            Pr[fun p : (Option (Nat × BitVec 256) × Nat) × QueryCache HashSpec =>
                p.1.1.isSome = false |
              (simulateQ HashSpec.randomOracle (hmsgGrind m rlo rhi)).run σ_R] =
            Pr[fun p : (Bool × Nat) × QueryCache HashSpec => p.1.1 = false |
              (simulateQ HashSpec.randomOracle
                (grind (fun k => qHmsg rlo (rhcOf rhi k) m) cpAccept T_CPORS 0)).run σ_R] := by
          rw [← hmap, simulateQ_map, StateT.run_map, probEvent_map]
          rfl
        rw [hev, hgrind]
      refine le_trans (probEvent_bind_split
        ((simulateQ HashSpec.randomOracle (hmsgGrind m rlo rhi)).run σ_R) _
        (fun p : (Option (Nat × BitVec 256) × Nat) × QueryCache HashSpec => p.1.1.isSome)
        (fun p : Bool × QueryCache HashSpec => p.1 = false)
        (badProb cpAccept ^ T_CPORS)
        ((ms.length : ℝ≥0∞) * badProb cpAccept ^ T_CPORS +
          (U.card : ℝ≥0∞) * badProb wotsDigestGood ^ T_WOTS)
        hfail_cp ?_) ?_
      · intro p hp_raw hsome
        rcases p with ⟨⟨gOpt, cpTrials⟩, σ_cp⟩
        cases gOpt with
        | none => simp at hsome
        | some pw =>
            rcases pw with ⟨ctr, hmsgDig⟩
            dsimp only
            have hp : InSupport (hmsgGrind m rlo rhi) σ_R ((some (ctr, hmsgDig), cpTrials), σ_cp) :=
              ⟨hp_raw⟩
            have hinv_cp : CacheInv sk ms U σ_cp :=
              hinv_R.preserve_inSupport hp
                (fun m' hm' _ _ _ _ => avoidsQuery_hmsgGrind_of_msg_ne (hne_ms m' hm'))
                (fun _ _ _ _ _ => avoidsQuery_hmsgGrind_of_tag m rlo rhi (by rw [queryTag_wotsInp]; decide))
            -- Step 4: `cpSign`
            simp only [bind_assoc]
            rw [simulateQ_bind, StateT.run_bind]
            refine probEvent_bind_inSupport
              (cpSign (hmsgPos hmsgDig) (cpSorted hmsgDig) sk) σ_cp _ _ _ fun r_f hr_f => ?_
            rcases r_f with ⟨⟨cpRoot, cpSig⟩, σ_f⟩
            dsimp only
            have hinv_f : CacheInv sk ms U σ_f :=
              hinv_cp.preserve_inSupport hr_f
                (fun _ _ _ _ _ _ => avoidsQuery_cpSign (notCpTag_of_hmsg (queryTag_hmsgInp _ _ _ _))
                  (hmsgPos hmsgDig) (cpSorted hmsgDig) sk)
                (fun _ _ _ _ _ => avoidsQuery_cpSign (notCpTag_of_digestC (queryTag_wotsInp _ _ _))
                  (hmsgPos hmsgDig) (cpSorted hmsgDig) sk)
            have hrep_cp : ∀ σ', CacheExtends σ_f σ' →
                (simulateQ HashSpec.randomOracle (cpRootPure (hmsgPos hmsgDig) sk)).run σ' =
                  pure (cpRoot, σ') :=
              fun σ' h' => replay_fst_inSupport
                (cpSign_fst_eq_pure (hmsgPos hmsgDig) (cpSorted hmsgDig) sk) hr_f h'
            -- Step 5: 5-layer `htSign`
            rw [simulateQ_bind, StateT.run_bind]
            refine htSign_potential_step sk ms (hmsgPos hmsgDig) cpRoot U σ_f _ _
              ((ms.length : ℝ≥0∞) * badProb cpAccept ^ T_CPORS) hinv_f hrep_cp ?_
            intro htSig htComp σ_ht hr_ht _ hinv_ht
            -- Step 6: `verifyTrace` via `verify_post_step` + IH
            dsimp only
            simp only [bind_assoc]
            rw [simulateQ_bind, StateT.run_bind]
            refine probEvent_bind_inSupport
              (verifyTrace m pk (encodeSig ⟨rlo, cpSig, htSig, rhcOf rhi ctr⟩)) σ_ht _ _ _ fun r_v hr_v => ?_
            rcases r_v with ⟨v, σ_v⟩
            dsimp only
            have ⟨hv_some, hinv_v⟩ :=
              verify_post_step hhon hr_kg hr_R hp hr_f ⟨hr_ht⟩ hr_v hinv_ht
            simp only [pure_bind, hv_some, Option.isSome_some]
            exact allHonestAux_fail_le hhon sk ms (erasePos U (hmsgPos hmsgDig)) σ_v hinv_v
      · rw [List.length_cons]
        push_cast
        ring_nf
        exact le_rfl

/-- Parameterized completeness for `specEveryMessageSucceeds` over all `2^256` messages. -/
theorem specEveryMessageSucceeds_completeness_of
    (hhon : HonestVerifyContract)
    (hbad_cp : badProb cpAccept ≤ ENNReal.ofReal (1 - 1 / 205400))
    (sk : SecretKey) :
    1 - FAILURE ≤ Pr[= true | withRandomOracle (specEveryMessageSucceeds sk)] := by
  rw [specEveryMessageSucceeds_eq_allHonestAux]
  apply probOutput_true_ge_of_false_le
  unfold withRandomOracle StateT.run'
  change Pr[= false | Prod.fst <$>
      (simulateQ HashSpec.randomOracle
        (allHonestAux sk (Finset.univ : Finset Message).toList true)).run ∅] ≤ FAILURE
  rw [probOutput_fst_map_eq_probEvent]
  have hinv0 := CacheInv.empty sk (Finset.univ : Finset Message).toList (Finset.nodup_toList _)
  have hfail := allHonestAux_fail_le hhon sk (Finset.univ : Finset Message).toList Finset.univ ∅ hinv0
  have hlen : ((Finset.univ : Finset Message).toList.length : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (256 : ℕ) := by
    rw [Finset.length_toList, Finset.card_univ]
    have hcard : Fintype.card Message = 2 ^ 256 := by simp [Message, Bytes]
    rw [hcard]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hcardU : ((Finset.univ : Finset WotsInst).card : ℝ≥0∞) = (WOTS_INST_COUNT : ℝ≥0∞) := by
    rw [Finset.card_univ, card_wotsInst]
  rw [hlen, hcardU] at hfail
  exact hfail.trans (wave3_joint_cutoff_ennreal hbad_cp badProb_wotsDigestGood_le_ofReal)

/-- **Wave 3 completeness for `specEveryMessageSucceeds` over all `2^256` messages.** -/
theorem specEveryMessageSucceeds_completeness (sk : SecretKey) :
    1 - FAILURE ≤ Pr[= true | withRandomOracle (specEveryMessageSucceeds sk)] :=
  specEveryMessageSucceeds_completeness_of
    verifyTrace_honest_of_sign_some badProb_cpAccept_le_ofReal sk

end ShrincsGolfCandidate.W3.Prob

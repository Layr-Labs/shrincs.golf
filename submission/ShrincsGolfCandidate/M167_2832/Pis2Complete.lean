import ShrincsGolfCandidate.M167_2832.SecProjO2Main

/-!
# PIS-2 (WP5): primary-cell completion of the chain starts (`Pis2Complete.lean`)

The PIS planted tables are the M167 planted tables followed by a deterministic completion
`completeV`. For every non-pad WOTS leaf, the starts at 4 *primary* chains are kept: a superset of
the chains that a signature at the leaf's target codeword (`wotsTarget wotsRaw w`) discloses.
Every other start of the leaf is recomputed as the value of the 4-wise family `F.start` at that
chain, for the coefficient vector interpolated through the 4 primary starts.

Under the skip rule (`SkipRuleW`: a target codeword discloses at most 3 starts):
* the completion never changes a disclosed start (`completeSv_disclosed`, `vAgreeOn_completeV`);
* some primary start is never disclosed, so every completed start is uniform given the
  disclosed ones; the step-0 charge `mS` of the M167 site bill carries over (`completeSv_uniform`).

Nothing here reads M167's private lemmas; only public `SecProjO2*` / `SecPatch` facts are used.
-/

namespace ShrincsGolfCandidate.M167_2832.Pis2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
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

/-! ### 1. 4-wise family and interpolation -/

/-- A 4-wise family of chain starts: at any 4 distinct chain points, coefficient vector ↦ starts is a
bijection. The concrete family (cubic over GF(2^128), polynomial basis) is supplied by WP1. -/
structure PisFamily where
  start : (Fin 4 → BitVec 128) → Fin 22 → BitVec 128
  fourWise : ∀ x : Fin 4 → Fin 22, Function.Injective x →
    Function.Bijective (fun a : Fin 4 → BitVec 128 => fun i => start a (x i))

variable (F : PisFamily)

/-- Interpolation through 4 distinct chain points. -/
noncomputable def interp (x : Fin 4 → Fin 22) (hx : Function.Injective x) :
    (Fin 4 → BitVec 128) → (Fin 4 → BitVec 128) :=
  (Equiv.ofBijective _ (F.fourWise x hx)).symm

theorem start_interp (x : Fin 4 → Fin 22) (hx : Function.Injective x) (vals : Fin 4 → BitVec 128)
    (i : Fin 4) : F.start (interp F x hx vals) (x i) = vals i :=
  congrFun ((Equiv.ofBijective _ (F.fourWise x hx)).apply_symm_apply vals) i

/-- With 3 of the 4 interpolation values fixed, the value at a 5th point is a bijective function of
the remaining one. -/
theorem start_interp_update_bijective (x : Fin 4 → Fin 22) (hx : Function.Injective x)
    (c : Fin 22) (hc : ∀ i, x i ≠ c) (i0 : Fin 4) (vals : Fin 4 → BitVec 128) :
    Function.Bijective
      (fun u : BitVec 128 => F.start (interp F x hx (Function.update vals i0 u)) c) := by
  rw [← Finite.injective_iff_bijective]
  intro u u' h
  have hy : Function.Injective (Function.update x i0 c) := by
    intro i j hij
    by_cases hi : i = i0 <;> by_cases hj : j = i0
    · rw [hi, hj]
    · rw [hi, Function.update_self, Function.update_of_ne hj] at hij
      exact absurd hij.symm (hc j)
    · rw [hj, Function.update_self, Function.update_of_ne hi] at hij
      exact absurd hij (hc i)
    · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij
      exact hx hij
  have hya : (fun i => F.start (interp F x hx (Function.update vals i0 u)) (Function.update x i0 c i)) =
      (fun i => F.start (interp F x hx (Function.update vals i0 u')) (Function.update x i0 c i)) := by
    funext i
    by_cases hi : i = i0
    · subst hi; simp only [Function.update_self]; exact h
    · simp only [Function.update_of_ne hi]
      rw [start_interp, start_interp, Function.update_of_ne hi, Function.update_of_ne hi]
  have haa := (F.fourWise _ hy).injective hya
  have hu := start_interp F x hx (Function.update vals i0 u) i0
  have hu' := start_interp F x hx (Function.update vals i0 u') i0
  rw [Function.update_self] at hu hu'
  rw [← hu, ← hu', haa]

/-! ### 2. Primary chains -/

theorem exists_four_superset {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) :
    ∃ T : Finset (Fin n), (S.card ≤ 4 → S ⊆ T) ∧ T.card = 4 := by
  by_cases h : S.card ≤ 4
  · obtain ⟨T, hST, hT⟩ := Finset.exists_superset_card_eq h (by simpa using hn)
    exact ⟨T, fun _ => hST, hT⟩
  · obtain ⟨T, -, hT⟩ := Finset.exists_superset_card_eq (s := (∅ : Finset (Fin n))) (n := 4)
      (by simp) (by simpa using hn)
    exact ⟨T, fun h' => absurd h' h, hT⟩

noncomputable def primSet {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) : Finset (Fin n) :=
  Classical.choose (exists_four_superset hn S)

theorem primSet_card {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) : (primSet hn S).card = 4 :=
  (Classical.choose_spec (exists_four_superset hn S)).2

theorem subset_primSet {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) (h : S.card ≤ 4) :
    S ⊆ primSet hn S :=
  (Classical.choose_spec (exists_four_superset hn S)).1 h

noncomputable def prim {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) : Fin 4 → Fin n :=
  (primSet hn S).orderEmbOfFin (primSet_card hn S)

theorem prim_injective {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) :
    Function.Injective (prim hn S) :=
  ((primSet hn S).orderEmbOfFin (primSet_card hn S)).injective

theorem prim_mem {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) (i : Fin 4) :
    prim hn S i ∈ primSet hn S :=
  Finset.orderEmbOfFin_mem _ _ i

theorem exists_prim_eq {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) {c : Fin n}
    (hc : c ∈ primSet hn S) : ∃ i, prim hn S i = c := by
  refine ⟨((primSet hn S).orderIsoOfFin (primSet_card hn S)).symm ⟨c, hc⟩, ?_⟩
  unfold prim
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem exists_prim_not_mem {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) (h : S.card ≤ 3) :
    ∃ i, prim hn S i ∉ S := by
  by_contra hall
  push Not at hall
  have hsub : primSet hn S ⊆ S := by
    intro c hc
    obtain ⟨i, rfl⟩ := exists_prim_eq hn S hc
    exact hall i
  have := Finset.card_le_card hsub
  rw [primSet_card] at this
  omega

theorem four_le_htL (l : Nat) : 4 ≤ htL l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htL]

/-- Chains of `w` disclosed by a signature at the target codeword `wotsTarget wotsRaw w`. -/
noncomputable def discSet (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf) :
    Finset (Fin (htL w.l.val)) :=
  match wotsTarget wotsRaw w with
  | some (_, cw) => Finset.univ.filter (fun c : Fin (htL w.l.val) => htW w.l.val - 1 ≤ wotsNat cw c.val)
  | none => ∅

/-- The 4 primary chains of `w`. -/
noncomputable def primW (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf) :
    Fin 4 → Fin (htL w.l.val) :=
  prim (four_le_htL w.l.val) (discSet wotsRaw w)

/-- Chain `c` of a layer-`l` leaf as a point of the 22-point family. -/
def chainPt (l : Nat) (c : Fin (htL l)) : Fin 22 := Fin.castLE (SecCircuit.htL_le_22 l) c

theorem chainPt_injective (l : Nat) : Function.Injective (chainPt l) :=
  Fin.castLE_injective (SecCircuit.htL_le_22 l)

noncomputable def primC (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf) :
    Fin 4 → Fin 22 :=
  fun i => chainPt w.l.val (primW wotsRaw w i)

theorem primC_injective (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf) :
    Function.Injective (primC wotsRaw w) :=
  (chainPt_injective _).comp (prim_injective _ _)

/-! ### 3. Completion -/

/-- Completed start table: non-pad leaves get the 4-wise values through their primary starts. -/
noncomputable def completeSv (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (sv : Seed → BitVec 128) : Seed → BitVec 128
  | .bgs11 pos ow lf => sv (.bgs11 pos ow lf)
  | .ht l tr lf ci =>
      if lf.val < htN l.val then
        F.start (interp F (primC wotsRaw ⟨l, tr, lf⟩) (primC_injective wotsRaw ⟨l, tr, lf⟩)
            (fun i => sv (.ht l tr lf (primW wotsRaw ⟨l, tr, lf⟩ i))))
          (chainPt l.val ci)
      else sv (.ht l tr lf ci)

/-- Completed circuit values (sites unchanged). -/
noncomputable def completeV (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (v : CircuitVals) :
    CircuitVals :=
  ⟨completeSv F wotsRaw v.sv, v.av, v.mv⟩

/-- PIS planted tables: the M167 tables with completed starts. -/
noncomputable def pisComplete (ω : FullSecrets M_FTS M_WOTS) : FullSecrets M_FTS M_WOTS :=
  { ω with v := completeV F ω.wotsRaw ω.v }

theorem completeV_av (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (v : CircuitVals) :
    (completeV F wotsRaw v).av = v.av := rfl

theorem completeSv_prim (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (sv : Seed → BitVec 128)
    (l : Fin D_LAYERS) (tr : Fin (2 ^ htTreeBits l.val)) (lf : Fin (2 ^ htHeight l.val)) (i : Fin 4) :
    completeSv F wotsRaw sv (.ht l tr lf (primW wotsRaw ⟨l, tr, lf⟩ i)) =
      sv (.ht l tr lf (primW wotsRaw ⟨l, tr, lf⟩ i)) := by
  simp only [completeSv]
  split_ifs with h
  · exact start_interp F _ _ _ i
  · rfl

/-! ### 4. Skip rule at the signer's target, and agreement on disclosed labels -/

/-- **Skip rule** at the signer's target: a target codeword discloses at most 3 starts. -/
def SkipRuleW : Prop :=
  ∀ (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf) (ctr : Nat) (cw : WotsDigits),
    wotsTarget wotsRaw w = some (ctr, cw) →
      (Finset.univ.filter (fun c : Fin (htL w.l.val) => htW w.l.val - 1 ≤ wotsNat cw c.val)).card ≤ 3

theorem discSet_card_le (hskip : SkipRuleW) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (w : WotsLeaf) : (discSet wotsRaw w).card ≤ 3 := by
  unfold discSet
  cases h : wotsTarget wotsRaw w with
  | none => simp
  | some p =>
    rcases p with ⟨ctr, cw⟩
    exact hskip wotsRaw w ctr cw h

theorem mem_discSet_of_disclosed (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hsw : ∀ w p, sw w = some p → wotsTarget wotsRaw w = some p)
    {l : Fin D_LAYERS} {tr : Fin (2 ^ htTreeBits l.val)} {lf : Fin (2 ^ htHeight l.val)}
    {ci : Fin (htL l.val)} (hd : Disclosed sd sw (.inl (.ht l tr lf ci))) :
    ci ∈ discSet wotsRaw ⟨l, tr, lf⟩ := by
  simp only [Disclosed] at hd
  obtain ⟨ctr0, cw0, hsw0, hle⟩ := hd
  have ht := hsw _ _ hsw0
  unfold discSet
  rw [ht]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hle

theorem mem_primSet_of_disclosed (hskip : SkipRuleW) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hsw : ∀ w p, sw w = some p → wotsTarget wotsRaw w = some p)
    {l : Fin D_LAYERS} {tr : Fin (2 ^ htTreeBits l.val)} {lf : Fin (2 ^ htHeight l.val)}
    {ci : Fin (htL l.val)} (hd : Disclosed sd sw (.inl (.ht l tr lf ci))) :
    ∃ i, primW wotsRaw ⟨l, tr, lf⟩ i = ci := by
  have hmem := mem_discSet_of_disclosed wotsRaw hsw hd
  have hcard := discSet_card_le hskip wotsRaw ⟨l, tr, lf⟩
  exact exists_prim_eq _ _ (subset_primSet _ _ (by omega) hmem)

/-- The completion never changes a disclosed start. -/
theorem completeSv_disclosed (hskip : SkipRuleW) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (sv : Seed → BitVec 128) {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hsw : ∀ w p, sw w = some p → wotsTarget wotsRaw w = some p) {s : Seed}
    (hd : Disclosed sd sw (.inl s)) : completeSv F wotsRaw sv s = sv s := by
  cases s with
  | bgs11 pos ow lf => rfl
  | ht l tr lf ci =>
    obtain ⟨i, hi⟩ := mem_primSet_of_disclosed hskip wotsRaw hsw hd
    have h := completeSv_prim F wotsRaw sv l tr lf i
    rw [hi] at h
    exact h

theorem vAgreeOn_completeV (hskip : SkipRuleW) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (v : CircuitVals) {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hsw : ∀ w p, sw w = some p → wotsTarget wotsRaw w = some p) :
    vAgreeOn (Disclosed sd sw) (completeV F wotsRaw v) v :=
  ⟨fun _ hs => completeSv_disclosed F hskip wotsRaw v.sv hsw hs, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ### 5. Uniformity of a completed undisclosed start under `sampleRem` -/

theorem sampleFnOnto_update_absorb {α β γ : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (f0 : α → β) (m : ProbComp β) (hm : Pr[⊥ | m] = 0) (a : α) (ha : a ∈ L)
    (k : (α → β) → ProbComp γ) :
    𝒮[sampleFnOnto L f0 m >>= fun f => m >>= fun u => k (Function.update f a u)] =
      𝒮[sampleFnOnto L f0 m >>= k] := by
  have hp : L.Perm (a :: L.erase a) := List.perm_cons_erase ha
  rw [evalSPMF_bind_left (sampleFnOnto_perm hp hnd f0 m) _,
    evalSPMF_bind_left (sampleFnOnto_perm hp hnd f0 m) k]
  simp only [sampleFnOnto, bind_assoc, pure_bind, Function.update_idem]
  rw [evalSPMF_bind_const_of_probFailure_zero m hm]
  exact evalSPMF_bind_bind_swap _ _ _

/-- Resampling one undisclosed start cell with a fresh uniform value leaves `sampleRem` unchanged. -/
theorem sampleRem_resample_seed {D : Finset Query} (hSeed : ∀ s : Seed, s ∈ domSeed D)
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)} (v0 : CircuitVals)
    {s : Seed} (hnot : ¬ Disclosed sd sw (.inl s)) :
    𝒮[sampleRem D sd sw v0 >>= fun p => ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun u =>
        pure ((p.1, (⟨Function.update p.2.sv s u, p.2.av, p.2.mv⟩ : CircuitVals)))] =
      𝒮[sampleRem D sd sw v0] := by
  classical
  have hmem : s ∈ (listSeed D).filter (fun s' => !decide (Disclosed sd sw (.inl s'))) := by
    rw [List.mem_filter]; exact ⟨(mem_listSeed D s).mpr (hSeed s), by simp [hnot]⟩
  have hnd : ((listSeed D).filter (fun s' => !decide (Disclosed sd sw (.inl s')))).Nodup :=
    (listSeed_nodup D).filter _
  unfold sampleRem
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr' _; intro sk
  have hswap : ∀ sv : Seed → BitVec 128,
      𝒮[sampleFnOnto ((listSite D).filter (fun s' => !decide (Disclosed sd sw (.inr s')))) v0.av
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
        sampleFnOnto ((listMid D).filter (fun p => !decide (MidDisclosed sd sw p))) v0.mv
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mv =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun u =>
          pure ((sk, (⟨Function.update sv s u, av, mv⟩ : CircuitVals)))] =
      𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun u =>
        sampleFnOnto ((listSite D).filter (fun s' => !decide (Disclosed sd sw (.inr s')))) v0.av
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
        sampleFnOnto ((listMid D).filter (fun p => !decide (MidDisclosed sd sw p))) v0.mv
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mv =>
          pure ((sk, (⟨Function.update sv s u, av, mv⟩ : CircuitVals)))] :=
    fun sv => (evalSPMF_bind_congr' _ fun av => evalSPMF_bind_bind_swap _ _ _).trans (evalSPMF_bind_bind_swap _ _ _)
  rw [evalSPMF_bind_congr' _ (fun sv => hswap sv)]
  exact sampleFnOnto_update_absorb _ hnd v0.sv _ (by simp) s hmem
    (fun sv => sampleFnOnto ((listSite D).filter (fun s' => !decide (Disclosed sd sw (.inr s')))) v0.av
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
        sampleFnOnto ((listMid D).filter (fun p => !decide (MidDisclosed sd sw p))) v0.mv
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mv =>
        pure ((sk, (⟨sv, av, mv⟩ : CircuitVals))))

theorem probEvent_bind_le_of_forall {α β : Type} (m : ProbComp α) (k : α → ProbComp β)
    (P : β → Prop) (b : ℝ≥0∞) (h : ∀ a, Pr[P | k a] ≤ b) : Pr[P | m >>= k] ≤ b := by
  rw [probEvent_bind_eq_tsum]
  calc ∑' a, Pr[= a | m] * Pr[P | k a] ≤ ∑' a, Pr[= a | m] * b :=
        ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)
    _ = (∑' a, Pr[= a | m]) * b := ENNReal.tsum_mul_right
    _ ≤ 1 * b := mul_le_mul' (by rw [tsum_probOutput_eq_sub]; exact tsub_le_self) le_rfl
    _ = b := one_mul b

theorem probEvent_uniform_bijective_seedNode {Φ : BitVec 128 → BitVec 128}
    (hΦ : Function.Bijective Φ) (x : Node) :
    Pr[fun u => seedNode (Φ u) = x | ($ᵗ BitVec 128 : ProbComp (BitVec 128))] ≤ mS := by
  have hmap : Pr[fun u => seedNode (Φ u) = x | ($ᵗ BitVec 128 : ProbComp (BitVec 128))] =
      Pr[fun y => seedNode y = x | Φ <$> ($ᵗ BitVec 128 : ProbComp (BitVec 128))] := by
    rw [probEvent_map]; rfl
  rw [hmap, probEvent_of_evalSPMF_eq (evalSPMF_map_bijective_uniform_cross (BitVec 128) Φ hΦ)]
  exact probEvent_uniform_seedNode_eq x

/-- **Step-0 charge under PIS.** Under the skip rule and `hsw`, an undisclosed start of a non-pad
leaf, after completion, hits a fixed node with probability at most `mS` under `sampleRem`. -/
theorem completeSv_uniform (hskip : SkipRuleW) {D : Finset Query} (hSeed : ∀ s : Seed, s ∈ domSeed D)
    (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)}
    (hsw : ∀ w p, sw w = some p → wotsTarget wotsRaw w = some p) (v0 : CircuitVals)
    {l : Fin D_LAYERS} {tr : Fin (2 ^ htTreeBits l.val)} {lf : Fin (2 ^ htHeight l.val)}
    {ci : Fin (htL l.val)} (hlf : lf.val < htN l.val)
    (hnd : ¬ Disclosed sd sw (.inl (.ht l tr lf ci))) (x : Node) :
    Pr[fun p : SecretKey × CircuitVals => seedNode (completeSv F wotsRaw p.2.sv (.ht l tr lf ci)) = x |
      sampleRem D sd sw v0] ≤ mS := by
  classical
  -- the never-disclosed primary chain `primW .. i0`
  obtain ⟨i0, hi0⟩ := exists_prim_not_mem (four_le_htL l.val) (discSet wotsRaw ⟨l, tr, lf⟩)
    (discSet_card_le hskip wotsRaw ⟨l, tr, lf⟩)
  have hfnd : ¬ Disclosed sd sw (.inl (.ht l tr lf (primW wotsRaw ⟨l, tr, lf⟩ i0))) := fun hd =>
    hi0 (mem_discSet_of_disclosed wotsRaw hsw hd)
  by_cases hprim : ∃ i, primW wotsRaw ⟨l, tr, lf⟩ i = ci
  · -- a primary undisclosed start: resample its own cell
    obtain ⟨i, hi⟩ := hprim
    rw [← probEvent_of_evalSPMF_eq (sampleRem_resample_seed hSeed v0 hnd)]
    refine probEvent_bind_le_of_forall _ _ _ _ fun p => ?_
    have hval : ∀ u : BitVec 128,
        completeSv F wotsRaw (Function.update p.2.sv (.ht l tr lf ci) u) (.ht l tr lf ci) = u := by
      intro u
      have h := completeSv_prim F wotsRaw (Function.update p.2.sv (.ht l tr lf ci) u) l tr lf i
      rw [hi, Function.update_self] at h
      exact h
    rw [probEvent_bind_eq_tsum]
    calc ∑' u, Pr[= u | ($ᵗ BitVec 128 : ProbComp (BitVec 128))] *
          Pr[fun p' : SecretKey × CircuitVals => seedNode (completeSv F wotsRaw p'.2.sv (.ht l tr lf ci)) = x |
            pure ((p.1, (⟨Function.update p.2.sv (.ht l tr lf ci) u, p.2.av, p.2.mv⟩ : CircuitVals)))]
        = Pr[fun u => seedNode u = x | ($ᵗ BitVec 128 : ProbComp (BitVec 128))] := by
          rw [probEvent_eq_tsum_ite]
          refine tsum_congr fun u => ?_
          rw [probEvent_pure]
          simp only [hval]
          split_ifs <;> simp
      _ ≤ mS := probEvent_uniform_seedNode_eq x
  · -- a non-primary start: resample the never-disclosed primary cell
    push Not at hprim
    rw [← probEvent_of_evalSPMF_eq (sampleRem_resample_seed hSeed v0 hfnd)]
    refine probEvent_bind_le_of_forall _ _ _ _ fun p => ?_
    have hval : ∀ u : BitVec 128,
        completeSv F wotsRaw (Function.update p.2.sv (.ht l tr lf (primW wotsRaw ⟨l, tr, lf⟩ i0)) u)
            (.ht l tr lf ci) =
          F.start (interp F (primC wotsRaw ⟨l, tr, lf⟩) (primC_injective wotsRaw ⟨l, tr, lf⟩)
              (Function.update (fun i => p.2.sv (.ht l tr lf (primW wotsRaw ⟨l, tr, lf⟩ i))) i0 u))
            (chainPt l.val ci) := by
      intro u
      simp only [completeSv, hlf, ↓reduceIte]
      congr 2
      funext i
      by_cases hii : i = i0
      · subst hii; simp only [Function.update_self]
      · have hne : (Seed.ht l tr lf (primW wotsRaw ⟨l, tr, lf⟩ i)) ≠
            (Seed.ht l tr lf (primW wotsRaw ⟨l, tr, lf⟩ i0)) := by
          intro he
          simp only [Seed.ht.injEq, heq_eq_eq, true_and] at he
          exact hii (prim_injective _ _ he)
        rw [Function.update_of_ne hne, Function.update_of_ne hii]
    have hbij := start_interp_update_bijective F (primC wotsRaw ⟨l, tr, lf⟩) (primC_injective wotsRaw ⟨l, tr, lf⟩)
      (chainPt l.val ci) (fun i hci => hprim i (chainPt_injective l.val hci)) i0
      (fun i => p.2.sv (.ht l tr lf (primW wotsRaw ⟨l, tr, lf⟩ i)))
    rw [probEvent_bind_eq_tsum]
    calc ∑' u, Pr[= u | ($ᵗ BitVec 128 : ProbComp (BitVec 128))] *
          Pr[fun p' : SecretKey × CircuitVals => seedNode (completeSv F wotsRaw p'.2.sv (.ht l tr lf ci)) = x |
            pure ((p.1, (⟨Function.update p.2.sv (.ht l tr lf (primW wotsRaw ⟨l, tr, lf⟩ i0)) u, p.2.av, p.2.mv⟩ :
              CircuitVals)))]
        = Pr[fun u => seedNode (F.start (interp F (primC wotsRaw ⟨l, tr, lf⟩) (primC_injective wotsRaw ⟨l, tr, lf⟩)
            (Function.update (fun i => p.2.sv (.ht l tr lf (primW wotsRaw ⟨l, tr, lf⟩ i))) i0 u))
              (chainPt l.val ci)) = x | ($ᵗ BitVec 128 : ProbComp (BitVec 128))] := by
          rw [probEvent_eq_tsum_ite]
          refine tsum_congr fun u => ?_
          rw [probEvent_pure]
          simp only [hval]
          split_ifs <;> simp
      _ ≤ mS := probEvent_uniform_bijective_seedNode hbij x

end ShrincsGolfCandidate.M167_2832.Pis2

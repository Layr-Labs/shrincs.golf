import ShrincsGolfCandidate.Bgs4.Ext2899.BlindProjO2SignCap

/-!
# EXT-15C-O2 · `BlindProjO2Factor.lean`: `revealStep` tower law + `H_msg`/`baseO` factoring
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjO2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.CarryCodebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BB2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjH
open scoped BigOperators ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt
attribute [local irreducible] plantedSig canonicalParsedSig encodeSig mkParsedSig fullOverlay
attribute [local irreducible] l3Fiber unifL3Fiber sampleL3Res

/-! ### 1. Lazy reveal `revealStep`, `initReveal`, and exact tower laws for `sampleRem` -/

noncomputable def revealStep (D : Finset Query) (r : Fin 208 → Fin Q_MSG)
    (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (sd' : List GoodDigest) (sw' : WotsLeaf → Option (Nat × WotsDigits))
    (v0 : CircuitVals) : ProbComp CircuitVals := by
  classical
  exact do
    let sv ← sampleFnOnto
      ((listSeed D).filter (fun s => decide (Disclosed2899 sd' sw' (.inl s)) && !decide (Disclosed2899 sd sw (.inl s))))
      v0.sv ($ᵗ BitVec 128 : ProbComp (BitVec 128))
    let av ← sampleFnOntoD
      ((listSite D).filter (fun s => decide (Disclosed2899 sd' sw' (.inr s)) && !decide (Disclosed2899 sd sw (.inr s))))
      v0.av (siteSampler r)
    return ⟨sv, av⟩

@[simp] theorem probFailure_revealStep (D : Finset Query) (r : Fin 208 → Fin Q_MSG)
    (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits))
    (sd' : List GoodDigest) (sw' : WotsLeaf → Option (Nat × WotsDigits))
    (v0 : CircuitVals) :
    Pr[⊥ | revealStep D r sd sw sd' sw' v0] = 0 := by
  classical
  simp [revealStep]

theorem l3ResConsistent_of_mem_support_revealStep {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    {r : Fin 208 → Fin Q_MSG}
    {sd sd' : List GoodDigest} {sw sw' : WotsLeaf → Option (Nat × WotsDigits)}
    {v0 : CircuitVals} (hl3 : l3ResConsistent r sd sw v0) {v1 : CircuitVals}
    (hv1 : v1 ∈ support (revealStep D r sd sw sd' sw' v0)) :
    l3ResConsistent r sd' sw' v1 := by
  classical
  unfold revealStep at hv1
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv1
  rcases hv1 with ⟨sv, _, av, hav, rfl⟩
  intro k hdisc'
  dsimp only
  by_cases hdisc : Disclosed2899 sd sw (.inr (l3NodeSite k))
  · have hnot : l3NodeSite k ∉ (listSite D).filter
        (fun s => decide (Disclosed2899 sd' sw' (.inr s)) && !decide (Disclosed2899 sd sw (.inr s))) := by
      simp [List.mem_filter, hdisc]
    rw [sampleFnOntoD_apply_not_mem _ _ _ hnot hav]
    exact hl3 k hdisc
  · have hmem : l3NodeSite k ∈ (listSite D).filter
        (fun s => decide (Disclosed2899 sd' sw' (.inr s)) && !decide (Disclosed2899 sd sw (.inr s))) := by
      rw [List.mem_filter]
      exact ⟨(mem_listSite D _).mpr (hSite _), by simp [hdisc', hdisc]⟩
    have hsup := sampleFnOntoD_apply_mem_support _ _ _ hmem hav
    rw [siteSampler_l3NodeSite] at hsup
    exact mem_l3Fiber_of_mem_support_unifL3Fiber hsup

/-- Generic 5-variable product-bind swap (avoids elaborating huge filter lists during swaps). -/
private theorem swap_reveal_helper {α β γ δ : Type}
    (mSk : ProbComp α) (mS1 : ProbComp β) (mS2 : β → ProbComp β)
    (mA1 : ProbComp γ) (mA2 : γ → ProbComp γ) (f : α → β → γ → ProbComp δ) :
    𝒮[mS1 >>= fun s1 => mA1 >>= fun a1 => mSk >>= fun sk => mS2 s1 >>= fun s2 => mA2 a1 >>= fun a2 => f sk s2 a2] =
      𝒮[mSk >>= fun sk => (mS1 >>= mS2) >>= fun s2 => (mA1 >>= mA2) >>= fun a2 => f sk s2 a2] := by
  simp only [bind_assoc]
  -- Move mSk past mS1 and mA1 on LHS
  trans 𝒮[mS1 >>= fun s1 => mSk >>= fun sk => mA1 >>= fun a1 => mS2 s1 >>= fun s2 => mA2 a1 >>= fun a2 => f sk s2 a2]
  · apply evalSPMF_bind_congr' _; intro s1
    exact evalSPMF_bind_bind_swap mA1 mSk _
  · rw [evalSPMF_bind_bind_swap mS1 mSk _]
    apply evalSPMF_bind_congr' _; intro sk
    apply evalSPMF_bind_congr' _; intro s1
    exact evalSPMF_bind_bind_swap mA1 (mS2 s1) _

theorem reveal_sampleRem_law (D : Finset Query) (r : Fin 208 → Fin Q_MSG)
    {sd sd' : List GoodDigest} {sw sw' : WotsLeaf → Option (Nat × WotsDigits)}
    (hmono : ∀ u, Disclosed2899 sd sw u → Disclosed2899 sd' sw' u) (v0 : CircuitVals) :
    𝒮[revealStep D r sd sw sd' sw' v0 >>= fun v1 => sampleRem D r sd' sw' v1] =
      𝒮[sampleRem D r sd sw v0] := by
  classical
  have hS := sampleFnOnto_split_filter (listSeed D) (listSeed_nodup D)
    (fun s => decide (Disclosed2899 sd sw (.inl s)))
    (fun s => decide (Disclosed2899 sd' sw' (.inl s)))
    (fun s hs => by simpa using hmono (.inl s) (of_decide_eq_true hs)) v0.sv ($ᵗ BitVec 128)
  have hA := sampleFnOntoD_split_filter (listSite D) (listSite_nodup D)
    (fun s => decide (Disclosed2899 sd sw (.inr s)))
    (fun s => decide (Disclosed2899 sd' sw' (.inr s)))
    (fun s hs => by simpa using hmono (.inr s) (of_decide_eq_true hs)) v0.av (siteSampler r)
  unfold revealStep sampleRem
  simp only [bind_assoc, pure_bind]
  rw [swap_reveal_helper]
  apply evalSPMF_bind_congr' _; intro sk
  rw [← evalSPMF_bind_left hS]
  apply evalSPMF_bind_congr' _; intro sv
  rw [← evalSPMF_bind_left hA]

noncomputable def initReveal (D : Finset Query) : ProbComp CircuitVals := by
  classical
  exact do
    let sv ← sampleFnOnto ((listSeed D).filter (fun s => decide (Disclosed2899 [] (fun _ => none) (.inl s))))
      (fun _ => 0) ($ᵗ BitVec 128 : ProbComp (BitVec 128))
    let av ← sampleFnOnto ((listSite D).filter (fun s => decide (Disclosed2899 [] (fun _ => none) (.inr s))))
      (fun _ => 0) ($ᵗ BitVec 256 : ProbComp (BitVec 256))
    return ⟨sv, av⟩

theorem vAgreeOn_of_mem_support_sampleRem {D : Finset Query} {r : Fin 208 → Fin Q_MSG}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)} {v0 : CircuitVals}
    {p : SecretKey × CircuitVals} (hp : p ∈ support (sampleRem D r sd sw v0)) :
    vAgreeOn (Disclosed2899 sd sw) p.2 v0 := by
  classical
  unfold sampleRem at hp
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  rcases hp with ⟨sk, _, sv, hsv, av, hav, rfl⟩
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · exact sampleFnOnto_apply_not_mem _ _ _ (by simp [List.mem_filter, hs]) hsv
  · exact sampleFnOntoD_apply_not_mem _ _ _ (by simp [List.mem_filter, hs]) hav

private theorem sampleFnOnto_l3List (L : List (Fin 208)) (hnd : L.Nodup)
    (f0 : Site → BitVec 256) (r0 : Fin 208 → Fin Q_MSG) :
    𝒮[sampleFnOnto (L.map l3NodeSite) f0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      𝒮[sampleFnOnto L r0 sampleL3Res >>= fun r =>
        sampleFnOntoD (L.map l3NodeSite) f0 (siteSampler r)] := by
  induction L with
  | nil => simp [sampleFnOnto, sampleFnOntoD]
  | cons k rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, sampleFnOnto, bind_assoc, pure_bind]
    rw [evalSPMF_bind_left unif256_eq_sampleL3Res_bind_fiber]
    simp only [bind_assoc, pure_bind]
    apply evalSPMF_bind_congr' _; intro rk
    trans 𝒮[unifL3Fiber rk >>= fun x =>
        (sampleFnOnto rest r0 sampleL3Res >>= fun r =>
          sampleFnOntoD (rest.map l3NodeSite) f0 (siteSampler r)) >>= fun f =>
        pure (Function.update f (l3NodeSite k) x)]
    · apply evalSPMF_bind_congr' _; intro x
      exact evalSPMF_bind_left (ih hnd.2) _
    · simp only [bind_assoc, pure_bind]
      rw [evalSPMF_bind_bind_swap]
      apply evalSPMF_bind_congr' _; intro r
      have hcongr : sampleFnOntoD (rest.map l3NodeSite) f0 (siteSampler (Function.update r k rk)) =
          sampleFnOntoD (rest.map l3NodeSite) f0 (siteSampler r) := by
        refine sampleFnOntoD_congr _ _ fun s hs => ?_
        rcases List.mem_map.mp hs with ⟨k', hk', rfl⟩
        have hne : k' ≠ k := fun h => hnd.1 (h ▸ hk')
        simp [siteSampler_l3NodeSite, Function.update_of_ne hne]
      simp only [sampleFnOntoD, siteSampler_l3NodeSite, Function.update_self, hcongr, bind_assoc, pure_bind]

theorem sampleFn_listSite_split_l3 (D : Finset Query) (hSite : ∀ s : Site, s ∈ domSite D) :
    𝒮[sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      𝒮[sampleFn (List.finRange 208) ⟨0, by decide⟩ sampleL3Res >>= fun r =>
        sampleFnOntoD (listSite D) (fun _ => 0) (siteSampler r)] := by
  classical
  rw [← sampleFnOnto_const_eq_sampleFn]
  have hperm : ((listSite D).filter (fun s => (l3SiteIdx s).isSome)).Perm ((List.finRange 208).map l3NodeSite) := by
    refine (List.perm_ext_iff_of_nodup ((listSite_nodup D).filter _)
      ((List.nodup_finRange 208).map l3NodeSite_inj)).mpr fun s => ?_
    simp only [List.mem_filter, List.mem_map, List.mem_finRange, true_and]
    constructor
    · intro ⟨_, hsome⟩
      cases h : l3SiteIdx s with
      | none => simp [h] at hsome
      | some k => exact ⟨k, (eq_l3NodeSite_of_l3SiteIdx h).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(mem_listSite D _).mpr (hSite _), by simp [l3SiteIdx_l3NodeSite]⟩
  have hL : 𝒮[sampleFnOnto (listSite D) (fun _ => 0) ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      𝒮[sampleFnOnto ((listSite D).filter (fun s => (l3SiteIdx s).isSome)) (fun _ => 0) ($ᵗ BitVec 256) >>= fun av1 =>
        sampleFnOnto ((listSite D).filter (fun s => !(l3SiteIdx s).isSome)) av1 ($ᵗ BitVec 256)] := by
    have h := sampleFnOnto_split_filter (listSite D) (listSite_nodup D)
      (fun _ => false) (fun s => (l3SiteIdx s).isSome) (fun _ hf => by cases hf) (fun _ => 0) ($ᵗ BitVec 256)
    simpa only [Bool.not_false, Bool.and_true, List.filter_true] using h
  rw [hL, evalSPMF_bind_left (sampleFnOnto_perm hperm ((listSite_nodup D).filter _) _ _),
    evalSPMF_bind_left (sampleFnOnto_l3List (List.finRange 208) (List.nodup_finRange 208) (fun _ => 0) (fun _ => ⟨0, by decide⟩))]
  rw [sampleFnOnto_const_eq_sampleFn]
  simp only [bind_assoc]
  apply evalSPMF_bind_congr' _; intro r
  have hR : 𝒮[sampleFnOntoD (listSite D) (fun _ => 0) (siteSampler r)] =
      𝒮[sampleFnOntoD ((listSite D).filter (fun s => (l3SiteIdx s).isSome)) (fun _ => 0) (siteSampler r) >>= fun av1 =>
        sampleFnOntoD ((listSite D).filter (fun s => !(l3SiteIdx s).isSome)) av1 (siteSampler r)] := by
    have h := sampleFnOntoD_split_filter (listSite D) (listSite_nodup D)
      (fun _ => false) (fun s => (l3SiteIdx s).isSome) (fun _ hf => by cases hf) (fun _ => 0) (siteSampler r)
    simpa only [Bool.not_false, Bool.and_true, List.filter_true] using h
  rw [hR, evalSPMF_bind_left (sampleFnOntoD_perm hperm ((listSite_nodup D).filter _) _ _)]
  apply evalSPMF_bind_congr' _; intro av1
  have hnonL3 : sampleFnOntoD ((listSite D).filter (fun s => !(l3SiteIdx s).isSome)) av1 (siteSampler r) =
      sampleFnOnto ((listSite D).filter (fun s => !(l3SiteIdx s).isSome)) av1 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
    rw [← sampleFnOntoD_const]
    refine sampleFnOntoD_congr _ _ fun s hs => ?_
    have hnot : l3SiteIdx s = none := by
      have h1 := (List.mem_filter.mp hs).2
      cases h : l3SiteIdx s with
      | none => rfl
      | some _ => simp [h] at h1
    exact siteSampler_of_none r hnot
  rw [hnonL3]

private theorem swap_pair_out {α β γ δ ε ζ : Type}
    (m1 : ProbComp α) (m2 : ProbComp β) (m3 : ProbComp γ) (m4 : ProbComp δ) (m5 : ProbComp ε)
    (f : α → β → γ → δ → ε → ProbComp ζ) :
    𝒮[m1 >>= fun a => m2 >>= fun b => m3 >>= fun c => m4 >>= fun d => m5 >>= fun e => f a b c d e] =
      𝒮[m4 >>= fun d => m5 >>= fun e => m1 >>= fun a => m2 >>= fun b => m3 >>= fun c => f a b c d e] := by
  have h1 : ∀ a b, 𝒮[m3 >>= fun c => m4 >>= fun d => m5 >>= fun e => f a b c d e] =
      𝒮[m4 >>= fun d => m5 >>= fun e => m3 >>= fun c => f a b c d e] := fun a b => by
    rw [evalSPMF_bind_bind_swap m3 m4]
    apply evalSPMF_bind_congr' _; intro d
    exact evalSPMF_bind_bind_swap m3 m5 _
  have h2 : ∀ a, 𝒮[m2 >>= fun b => m3 >>= fun c => m4 >>= fun d => m5 >>= fun e => f a b c d e] =
      𝒮[m4 >>= fun d => m5 >>= fun e => m2 >>= fun b => m3 >>= fun c => f a b c d e] := fun a => by
    trans 𝒮[m2 >>= fun b => m4 >>= fun d => m5 >>= fun e => m3 >>= fun c => f a b c d e]
    · apply evalSPMF_bind_congr' _; intro b; exact h1 a b
    · rw [evalSPMF_bind_bind_swap m2 m4]
      apply evalSPMF_bind_congr' _; intro d
      exact evalSPMF_bind_bind_swap m2 m5 _
  trans 𝒮[m1 >>= fun a => m4 >>= fun d => m5 >>= fun e => m2 >>= fun b => m3 >>= fun c => f a b c d e]
  · apply evalSPMF_bind_congr' _; intro a; exact h2 a
  · rw [evalSPMF_bind_bind_swap m1 m4]
    apply evalSPMF_bind_congr' _; intro d
    exact evalSPMF_bind_bind_swap m1 m5 _

theorem sampleFullSecrets_factor (D : Finset Query) (hSite : ∀ s : Site, s ∈ domSite D) :
    𝒮[sampleFullSecrets M_FTS M_WOTS D] =
      𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
        sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw =>
        sampleFn (List.finRange 208) ⟨0, by decide⟩ sampleL3Res >>= fun r =>
        initReveal D >>= fun v0 =>
        sampleRem D r [] (fun _ => none) v0 >>= fun p =>
        pure (⟨p.1, p.2, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)] := by
  classical
  have hS0 : 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))] =
      𝒮[sampleFnOnto ((listSeed D).filter (fun s => decide (Disclosed2899 [] (fun _ => none) (.inl s))))
          (fun _ => 0) ($ᵗ BitVec 128) >>= fun sv1 =>
        sampleFnOnto ((listSeed D).filter (fun s => !decide (Disclosed2899 [] (fun _ => none) (.inl s))))
          sv1 ($ᵗ BitVec 128)] := by
    rw [← sampleFnOnto_const_eq_sampleFn]
    have h := sampleFnOnto_split_filter (listSeed D) (listSeed_nodup D)
      (fun _ => false) (fun s => decide (Disclosed2899 [] (fun _ => none) (.inl s)))
      (fun _ hf => by cases hf) (fun _ => 0) ($ᵗ BitVec 128)
    simpa only [Bool.not_false, Bool.and_true, List.filter_true] using h
  have hA0 : ∀ r : Fin 208 → Fin Q_MSG,
      𝒮[sampleFnOntoD (listSite D) (fun _ => 0) (siteSampler r)] =
      𝒮[sampleFnOnto ((listSite D).filter (fun s => decide (Disclosed2899 [] (fun _ => none) (.inr s))))
          (fun _ => 0) ($ᵗ BitVec 256) >>= fun av1 =>
        sampleFnOntoD ((listSite D).filter (fun s => !decide (Disclosed2899 [] (fun _ => none) (.inr s))))
          av1 (siteSampler r)] := by
    intro r
    have h := sampleFnOntoD_split_filter (listSite D) (listSite_nodup D)
      (fun _ => false) (fun s => decide (Disclosed2899 [] (fun _ => none) (.inr s)))
      (fun _ hf => by cases hf) (fun _ => 0) (siteSampler r)
    simp only [Bool.not_false, Bool.and_true, List.filter_true] at h
    have hinit : sampleFnOntoD ((listSite D).filter (fun s => decide (Disclosed2899 [] (fun _ => none) (.inr s))))
        (fun _ => 0) (siteSampler r) =
        sampleFnOnto ((listSite D).filter (fun s => decide (Disclosed2899 [] (fun _ => none) (.inr s))))
          (fun _ => 0) ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
      rw [← sampleFnOntoD_const]
      refine sampleFnOntoD_congr _ _ fun s hs => ?_
      have hdisc : Disclosed2899 [] (fun _ => none) (.inr s) := of_decide_eq_true (List.mem_filter.mp hs).2
      have hnotL3 : l3SiteIdx s = none := by
        cases hidx : l3SiteIdx s with
        | none => rfl
        | some k =>
          have hEq := eq_l3NodeSite_of_l3SiteIdx hidx
          subst hEq
          exact absurd hdisc (not_disclosed_empty_l3NodeSite k)
      exact siteSampler_of_none r hnotL3
    rwa [hinit] at h
  unfold sampleFullSecrets sampleFullSecretsForSk initReveal sampleRem
  simp only [bind_assoc, pure_bind]
  rw [swap_pair_out]
  apply evalSPMF_bind_congr' _; intro prfMsg
  apply evalSPMF_bind_congr' _; intro wotsRaw
  -- Move `r` out of the `av` draw
  have hmoveR : 𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
      sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv =>
      sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
      pure (⟨sk, ⟨sv, av⟩, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)] =
      𝒮[sampleFn (List.finRange 208) ⟨0, by decide⟩ sampleL3Res >>= fun r =>
        ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
        sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv =>
        sampleFnOntoD (listSite D) (fun _ => 0) (siteSampler r) >>= fun av =>
        pure (⟨sk, ⟨sv, av⟩, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)] := by
    trans 𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk =>
        sampleFn (List.finRange 208) ⟨0, by decide⟩ sampleL3Res >>= fun r =>
        sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv =>
        sampleFnOntoD (listSite D) (fun _ => 0) (siteSampler r) >>= fun av =>
        pure (⟨sk, ⟨sv, av⟩, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)]
    · apply evalSPMF_bind_congr' _; intro sk
      trans 𝒮[sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv =>
          sampleFn (List.finRange 208) ⟨0, by decide⟩ sampleL3Res >>= fun r =>
          sampleFnOntoD (listSite D) (fun _ => 0) (siteSampler r) >>= fun av =>
          pure (⟨sk, ⟨sv, av⟩, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS)]
      · apply evalSPMF_bind_congr' _; intro sv
        simpa only [bind_assoc] using evalSPMF_bind_left (sampleFn_listSite_split_l3 D hSite)
          (fun av => pure (⟨sk, ⟨sv, av⟩, prfMsg, wotsRaw⟩ : FullSecrets M_FTS M_WOTS))
      · exact evalSPMF_bind_bind_swap _ _ _
    · exact evalSPMF_bind_bind_swap _ _ _
  rw [hmoveR]
  apply evalSPMF_bind_congr' _; intro r
  symm
  rw [swap_reveal_helper]
  apply evalSPMF_bind_congr' _; intro sk
  rw [← evalSPMF_bind_left hS0]
  apply evalSPMF_bind_congr' _; intro sv
  rw [← evalSPMF_bind_left (hA0 r)]

/-! ### 2. Eliminating `overlayRun` and splitting `H_msg` from `shared` -/

noncomputable def signStepDetPure (sgn : SignProg) (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (st : DetState) (msg : Message) : Option (Bytes S_BYTES) × DetState :=
  let found := evalWithAnswerFn baseH (prSearch ω msg M_FTS 0)
  let htrace := queriedOn baseH (prSearch ω msg M_FTS 0)
  let out := if signAccepts sgn baseH ω.prfMsg ω.wotsRaw msg then
      found.bind (fun p => plantedSig ω msg p.1 p.2)
    else none
  signFromFound ω { st with honestH := htrace ++ st.honestH } msg found out

noncomputable def detachedQueryPure (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (st : DetState) (q : Query) : OracleComp World (BitVec 256 × DetState) :=
  match allowedAns ω st q with
  | some ans => pure (ans, st)
  | none =>
      if (hMsgFrame q).isSome then
        pure (baseH q, recordBadDet ω st q (baseH q))
      else do
        let y ← (liftM (World.query (.inr q)) : OracleComp World (BitVec 256))
        pure (y, recordBadDet ω st q y)

noncomputable def detachedRunHashPure {α : Type} (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS) :
    OracleComp HashSpec α → DetState → OracleComp World (α × DetState) :=
  OracleComp.construct
    (fun a st => pure (a, st))
    (fun q _ recur st => detachedQueryPure baseH ω st q >>= fun p => recur p.1 p.2)

noncomputable def detachedInteractPure {α : Type} (sgn : SignProg) (baseH : Hash)
    (ω : FullSecrets M_FTS M_WOTS) :
    OracleComp (World + SigningSpec bgs4Sizes) α → Nat → Nat → DetState →
    OracleComp World (Option (α × Nat) × DetState) :=
  OracleComp.construct
    (fun a rem _ st => pure (some (a, rem), st))
    (fun q _ recur rem srem st =>
      match q with
      | .inl (.inl coin) =>
          (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x => recur x rem srem st
      | .inl (.inr hq) =>
          if rem = 0 then pure (none, st)
          else detachedQueryPure baseH ω st hq >>= fun p => recur p.1 (rem - 1) srem p.2
      | .inr msg =>
          if rem = 0 ∨ srem = 0 then pure (none, st)
          else
            let p := signStepDetPure sgn baseH ω st msg
            recur p.1 (rem - 1) (srem - 1) p.2)

noncomputable def detachedFinalPure (sgn : SignProg) (baseH : Hash) (ω : FullSecrets M_FTS M_WOTS)
    (Q : Nat) (adv : Adversary bgs4Sizes) : OracleComp World DetState := do
  let pk := pkRootOf (ω.v.av topRootSite)
  let (res, st1) ← detachedInteractPure sgn baseH ω (adv pk) Q (min Q LIFETIME) (initDetState ω.v)
  match res with
  | some (some forgery, remAfter) =>
      if st1.log.Contains forgery.message forgery.signature then pure st1
      else
        let (_, st2) ← detachedRunHashPure baseH ω
          (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) st1
        pure st2
  | _ => pure st1

theorem simulateQ_fixed_detachedQuery_eq_pure {base baseH : Hash}
    (hH : ∀ q, (hMsgFrame q).isSome → base q = baseH q)
    (ω : FullSecrets M_FTS M_WOTS) (st : DetState) (q : Query) :
    simulateQ (fixed base) (detachedQuery ω st q) =
      simulateQ (fixed base) (detachedQueryPure baseH ω st q) := by
  unfold detachedQuery detachedQueryPure
  cases allowedAns ω st q with
  | some ans => rfl
  | none =>
    by_cases hh : (hMsgFrame q).isSome
    · rw [if_pos hh]
      simp only [simulateQ_bind, simulateQ_spec_query, fixed, pure_bind, simulateQ_pure, hH q hh]
    · rw [if_neg hh]

theorem simulateQ_fixed_detachedRunHash_eq_pure {α : Type} {base baseH : Hash}
    (hH : ∀ q, (hMsgFrame q).isSome → base q = baseH q)
    (ω : FullSecrets M_FTS M_WOTS) (p : OracleComp HashSpec α) :
    ∀ st, simulateQ (fixed base) (detachedRunHash ω p st) =
      simulateQ (fixed base) (detachedRunHashPure baseH ω p st) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro st; rfl
  | query_bind q k ih =>
    intro st
    change simulateQ (fixed base) (detachedQuery ω st q >>= fun p => detachedRunHash ω (k p.1) p.2) =
      simulateQ (fixed base) (detachedQueryPure baseH ω st q >>= fun p => detachedRunHashPure baseH ω (k p.1) p.2)
    rw [simulateQ_bind, simulateQ_bind, simulateQ_fixed_detachedQuery_eq_pure hH]
    exact bind_congr fun p => ih p.1 p.2

theorem simulateQ_fixed_detachedInteract_eq_pure {α : Type} {sgn : SignProg}
    (hI : SignIface sgn) (hCap : SignOutDetCap sgn) {base baseH : Hash}
    (hH : ∀ q, (hMsgFrame q).isSome → base q = baseH q)
    (ω : FullSecrets M_FTS M_WOTS) (p : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ rem srem st, simulateQ (fixed base) (detachedInteract sgn ω p rem srem st) =
      simulateQ (fixed base) (detachedInteractPure sgn baseH ω p rem srem st) := by
  have hHw : ∀ r m, base (wireHMsg r m) = baseH (wireHMsg r m) :=
    fun r m => hH _ (by rw [hMsgFrame_wireHMsg]; rfl)
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem st; rfl
  | query_bind q k ih =>
    intro rem srem st
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        change simulateQ (fixed base) ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            detachedInteract sgn ω (k x) rem srem st) =
          simulateQ (fixed base) ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            detachedInteractPure sgn baseH ω (k x) rem srem st)
        rw [simulateQ_bind, simulateQ_bind]
        exact bind_congr fun x => ih x rem srem st
      | inr hq =>
        change simulateQ (fixed base) (if rem = 0 then pure (none, st) else
            detachedQuery ω st hq >>= fun p => detachedInteract sgn ω (k p.1) (rem - 1) srem p.2) =
          simulateQ (fixed base) (if rem = 0 then pure (none, st) else
            detachedQueryPure baseH ω st hq >>= fun p => detachedInteractPure sgn baseH ω (k p.1) (rem - 1) srem p.2)
        split_ifs
        · rfl
        · rw [simulateQ_bind, simulateQ_bind, simulateQ_fixed_detachedQuery_eq_pure hH]
          exact bind_congr fun p => ih p.1 (rem - 1) srem p.2
    | inr msg =>
      change simulateQ (fixed base) (if rem = 0 ∨ srem = 0 then pure (none, st) else
          signStepDet sgn ω st msg >>= fun p => detachedInteract sgn ω (k p.1) (rem - 1) (srem - 1) p.2) =
        simulateQ (fixed base) (if rem = 0 ∨ srem = 0 then pure (none, st) else
          let p := signStepDetPure sgn baseH ω st msg
          detachedInteractPure sgn baseH ω (k p.1) (rem - 1) (srem - 1) p.2)
      split_ifs
      · rfl
      · rw [simulateQ_bind, simulateQ_fixed_signStepDet, pure_bind]
        have hsp : signStepDetFixed sgn ω base st msg = signStepDetPure sgn baseH ω st msg := by
          unfold signStepDetFixed signStepDetPure
          have hc := prSearch_congr (ω₁ := ω) (ω₂ := ω) hHw rfl rfl rfl msg M_FTS 0
          rw [hc.1, hc.2, eval_sgn_fullOverlay_eq hI hCap hHw ω msg]
        rw [hsp]
        exact ih _ (rem - 1) (srem - 1) _

theorem simulateQ_fixed_detachedFinal_eq_pure {sgn : SignProg}
    (hI : SignIface sgn) (hCap : SignOutDetCap sgn) {base baseH : Hash}
    (hH : ∀ q, (hMsgFrame q).isSome → base q = baseH q)
    (ω : FullSecrets M_FTS M_WOTS) (Q : Nat) (adv : Adversary bgs4Sizes) :
    simulateQ (fixed base) (detachedFinal sgn ω Q adv) =
      simulateQ (fixed base) (detachedFinalPure sgn baseH ω Q adv) := by
  unfold detachedFinal detachedFinalPure
  rw [simulateQ_bind, simulateQ_bind, simulateQ_fixed_detachedInteract_eq_pure hI hCap hH]
  refine bind_congr fun r => ?_
  rcases r with ⟨_ | ⟨_ | forgery, remAfter⟩, st1⟩
  · rfl
  · rfl
  · dsimp only
    split_ifs
    · rfl
    · rw [simulateQ_bind, simulateQ_bind, simulateQ_fixed_detachedRunHash_eq_pure hH]

theorem footprint_detachedFinal_subset_allDomain (sgn : SignProg) (ω : FullSecrets M_FTS M_WOTS)
    (Q : Nat) (adv : Adversary bgs4Sizes) :
    footprint (detachedFinal sgn ω Q adv) ⊆ allDomain sgn Q adv := by
  have h := footprint_detachedGame_subset_allDomain sgn ω Q adv
  rw [detachedGame_eq_map] at h
  have hmap : ∀ {α β : Type} (f : α → β) (p : OracleComp World α), footprint (f <$> p) = footprint p := by
    intro α β f p
    induction p using OracleComp.inductionOn with
    | pure a => simp
    | query_bind q k ih =>
      ext r
      cases q with
      | inl coin =>
        change r ∈ footprint ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun v => f <$> k v) ↔ _
        rw [mem_footprint_query_inl, mem_footprint_query_inl]
        simp_rw [ih]
      | inr hq =>
        change r ∈ footprint ((liftM (World.query (.inr hq)) : OracleComp World _) >>= fun v => f <$> k v) ↔ _
        rw [mem_footprint_query_inr, mem_footprint_query_inr]
        simp_rw [ih]
  rwa [hmap] at h

theorem footprint_detachedFinalPure_subset (sgn : SignProg) (baseH : Hash)
    (ω : FullSecrets M_FTS M_WOTS) (Q : Nat) (adv : Adversary bgs4Sizes) :
    footprint (detachedFinalPure sgn baseH ω Q adv) ⊆
      (allDomain sgn Q adv).filter (fun q => (hMsgFrame q).isNone) := by
  have hrun : ∀ {α : Type} (p : OracleComp HashSpec α) st,
      footprint (detachedRunHashPure baseH ω p st) ⊆
        (footprint (liftM p : OracleComp World α)).filter (fun r => (hMsgFrame r).isNone) := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure a => intro st; simp [detachedRunHashPure]
    | query_bind q k ih =>
      intro st r hr
      change r ∈ footprint (detachedQueryPure baseH ω st q >>= fun p => detachedRunHashPure baseH ω (k p.1) p.2) at hr
      unfold detachedQueryPure at hr
      generalize allowedAns ω st q = oa at hr
      cases oa with
      | some ans =>
        simp only [pure_bind] at hr
        have h1 := Finset.mem_filter.mp (ih ans st hr)
        exact Finset.mem_filter.mpr ⟨(mem_footprint_query_inr q _ r).mpr (Or.inr ⟨ans, h1.1⟩), h1.2⟩
      | none =>
        by_cases hh : (hMsgFrame q).isSome
        · rw [if_pos hh, pure_bind] at hr
          have h1 := Finset.mem_filter.mp (ih (baseH q) _ hr)
          exact Finset.mem_filter.mpr ⟨(mem_footprint_query_inr q _ r).mpr (Or.inr ⟨baseH q, h1.1⟩), h1.2⟩
        · rw [if_neg hh] at hr
          simp only [bind_assoc, pure_bind] at hr
          rcases (mem_footprint_query_inr q _ r).mp hr with rfl | ⟨y, hy⟩
          · exact Finset.mem_filter.mpr ⟨(mem_footprint_query_inr r _ r).mpr (Or.inl rfl), by simpa using hh⟩
          · have h1 := Finset.mem_filter.mp (ih y _ hy)
            exact Finset.mem_filter.mpr ⟨(mem_footprint_query_inr q _ r).mpr (Or.inr ⟨y, h1.1⟩), h1.2⟩
  have hint : ∀ {α : Type} (p : OracleComp (World + SigningSpec bgs4Sizes) α) rem srem st,
      footprint (detachedInteractPure sgn baseH ω p rem srem st) ⊆
        (interactFootprint p rem).filter (fun r => (hMsgFrame r).isNone) := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure a => intro rem srem st; simp [detachedInteractPure]
    | query_bind q k ih =>
      intro rem srem st r hr
      cases q with
      | inl qW =>
        cases qW with
        | inl coin =>
          change r ∈ footprint ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
              detachedInteractPure sgn baseH ω (k x) rem srem st) at hr
          obtain ⟨x, hx⟩ := (mem_footprint_query_inl coin _ r).mp hr
          have h1 := Finset.mem_filter.mp (ih x rem srem st hx)
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, mem_finsetUniv x, h1.1⟩, h1.2⟩
        | inr hq =>
          change r ∈ footprint (if rem = 0 then pure (none, st) else
              detachedQueryPure baseH ω st hq >>= fun p => detachedInteractPure sgn baseH ω (k p.1) (rem - 1) srem p.2) at hr
          by_cases h0 : rem = 0
          · rw [if_pos h0] at hr; simp at hr
          · rw [if_neg h0] at hr
            refine Finset.mem_filter.mpr ?_
            show r ∈ (if rem = 0 then ∅ else insert hq ((finsetUniv (BitVec 256)).biUnion
              (fun ans => interactFootprint (k ans) (rem - 1)))) ∧ _
            rw [if_neg h0]
            have hlift : ∀ v st', r ∈ footprint (detachedInteractPure sgn baseH ω (k v) (rem - 1) srem st') →
                r ∈ insert hq ((finsetUniv (BitVec 256)).biUnion (fun ans => interactFootprint (k ans) (rem - 1))) ∧
                  (hMsgFrame r).isNone = true := by
              intro v st' hv
              have h1 := Finset.mem_filter.mp (ih v (rem - 1) srem st' hv)
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v, mem_finsetUniv v, h1.1⟩), h1.2⟩
            unfold detachedQueryPure at hr
            generalize allowedAns ω st hq = oa at hr
            cases oa with
            | some ans => rw [pure_bind] at hr; exact hlift ans st hr
            | none =>
              by_cases hh : (hMsgFrame hq).isSome
              · rw [if_pos hh, pure_bind] at hr; exact hlift (baseH hq) _ hr
              · rw [if_neg hh] at hr
                simp only [bind_assoc, pure_bind] at hr
                rcases (mem_footprint_query_inr hq _ r).mp hr with rfl | ⟨y, hy⟩
                · exact ⟨Finset.mem_insert_self _ _, by simpa using hh⟩
                · exact hlift y _ hy
      | inr msg =>
        change r ∈ footprint (if rem = 0 ∨ srem = 0 then pure (none, st) else
            let p := signStepDetPure sgn baseH ω st msg
            detachedInteractPure sgn baseH ω (k p.1) (rem - 1) (srem - 1) p.2) at hr
        by_cases h0 : rem = 0
        · rw [if_pos (Or.inl h0)] at hr; simp at hr
        · by_cases hs0 : srem = 0
          · rw [if_pos (Or.inr hs0)] at hr; simp at hr
          · rw [if_neg (by simp [h0, hs0])] at hr
            have h1 := Finset.mem_filter.mp (ih _ (rem - 1) (srem - 1) _ hr)
            refine Finset.mem_filter.mpr ⟨?_, h1.2⟩
            show r ∈ if rem = 0 then ∅ else (finsetUniv (Option (Bytes S_BYTES))).biUnion (fun osig => interactFootprint (k osig) (rem - 1))
            rw [if_neg h0]
            exact Finset.mem_biUnion.mpr ⟨_, mem_finsetUniv _, h1.1⟩
  have hremLe : ∀ {α : Type} (p : OracleComp (World + SigningSpec bgs4Sizes) α) rem srem st r a remAfter,
      r ∈ support (detachedInteractPure sgn baseH ω p rem srem st) → r.1 = some (a, remAfter) → remAfter ≤ rem := by
    intro α p
    induction p using OracleComp.inductionOn with
    | pure a =>
      intro rem srem st r a' remAfter hr h1
      simp only [detachedInteractPure, OracleComp.construct_pure, support_pure, Set.mem_singleton_iff] at hr
      subst hr; injection h1 with hp; rw [(Prod.mk.inj hp).2]
    | query_bind q k ih =>
      intro rem srem st r a' remAfter hr h1
      cases q with
      | inl qW =>
        cases qW with
        | inl coin =>
          change r ∈ support ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
              detachedInteractPure sgn baseH ω (k x) rem srem st) at hr
          rcases (mem_support_bind_iff _ _ _).mp hr with ⟨x, _, hkx⟩
          exact ih x rem srem st r a' remAfter hkx h1
        | inr hq =>
          change r ∈ support (if rem = 0 then pure (none, st) else
              detachedQueryPure baseH ω st hq >>= fun p => detachedInteractPure sgn baseH ω (k p.1) (rem - 1) srem p.2) at hr
          by_cases h0 : rem = 0
          · rw [if_pos h0, support_pure, Set.mem_singleton_iff] at hr; subst hr; cases h1
          · rw [if_neg h0, mem_support_bind_iff] at hr
            rcases hr with ⟨p, _, hkp⟩
            exact (ih p.1 (rem - 1) srem p.2 r a' remAfter hkp h1).trans (Nat.sub_le _ _)
      | inr msg =>
        change r ∈ support (if rem = 0 ∨ srem = 0 then pure (none, st) else
            let p := signStepDetPure sgn baseH ω st msg
            detachedInteractPure sgn baseH ω (k p.1) (rem - 1) (srem - 1) p.2) at hr
        by_cases h0 : rem = 0 ∨ srem = 0
        · rw [if_pos h0, support_pure, Set.mem_singleton_iff] at hr; subst hr; cases h1
        · rw [if_neg h0] at hr
          exact (ih _ (rem - 1) (srem - 1) _ r a' remAfter hr h1).trans (Nat.sub_le _ _)
  unfold detachedFinalPure
  set pk := pkRootOf (ω.v.av topRootSite)
  have hsub1 : footprint (detachedInteractPure sgn baseH ω (adv pk) Q (min Q LIFETIME) (initDetState ω.v)) ⊆
      (allDomain sgn Q adv).filter (fun q => (hMsgFrame q).isNone) := by
    intro r hr
    have h1 := Finset.mem_filter.mp (hint (adv pk) Q (min Q LIFETIME) (initDetState ω.v) hr)
    exact Finset.mem_filter.mpr ⟨interactFootprint_subset_allDomain sgn Q adv pk h1.1, h1.2⟩
  have hfb : ∀ {α β : Type} (p : OracleComp World α) (k : α → OracleComp World β) (D : Finset Query),
      footprint p ⊆ D → (∀ x ∈ support p, footprint (k x) ⊆ D) → footprint (p >>= k) ⊆ D := by
    intro α β p k D hp hk
    induction p using OracleComp.inductionOn with
    | pure a => simpa only [pure_bind] using hk a (by simp)
    | query_bind q f ih =>
      rw [bind_assoc]; intro r hr
      cases q with
      | inl coin =>
        obtain ⟨v, hv⟩ := (mem_footprint_query_inl coin _ r).mp hr
        exact ih v (fun q' hq' => hp ((mem_footprint_query_inl coin f q').mpr ⟨v, hq'⟩))
          (fun x hx => hk x ((mem_support_bind_iff _ _ _).mpr ⟨v, by simp, hx⟩)) hv
      | inr hq =>
        rcases (mem_footprint_query_inr hq _ r).mp hr with rfl | ⟨v, hv⟩
        · exact hp ((mem_footprint_query_inr r f r).mpr (Or.inl rfl))
        · exact ih v (fun q' hq' => hp ((mem_footprint_query_inr hq f q').mpr (Or.inr ⟨v, hq'⟩)))
            (fun x hx => hk x ((mem_support_bind_iff _ _ _).mpr ⟨v, by simp, hx⟩)) hv
  apply hfb _ _ _ hsub1
  intro ⟨res, st1⟩ hres
  cases res with
  | none => simp
  | some p =>
    rcases p with ⟨osig, remAfter⟩
    cases osig with
    | none => simp
    | some forgery =>
      dsimp only
      have hrl := hremLe (adv pk) Q (min Q LIFETIME) (initDetState ω.v) (some (some forgery, remAfter), st1)
        (some forgery) remAfter hres rfl
      split_ifs
      · simp
      · apply footprint_bind_subset_union
        · refine (hrun _ st1).trans ?_
          intro r hr
          have h1 := Finset.mem_filter.mp hr
          refine Finset.mem_filter.mpr ⟨?_, h1.2⟩
          have hcut : ∀ {γ : Type} (prog : OracleComp HashSpec γ) {r1 r2 : Nat}, r1 ≤ r2 →
              footprint (liftM (cut (fun _ => 1) prog r1) : OracleComp World _) ⊆
              footprint (liftM (cut (fun _ => 1) prog r2) : OracleComp World _) := by
            intro γ prog
            induction prog using OracleComp.inductionOn with
            | pure a => intro _ _ _; simp [cut_pure]
            | query_bind q f ih =>
              intro r1 r2 hle; rw [cut_query, cut_query]
              by_cases hc1 : 1 ≤ r1
              · rw [if_pos hc1, if_pos (le_trans hc1 hle)]
                intro r' hr'
                change r' ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= fun v => liftM (cut (fun _ => 1) (f v) (r1 - 1))) at hr'
                change r' ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= fun v => liftM (cut (fun _ => 1) (f v) (r2 - 1)))
                rcases (mem_footprint_query_inr q _ r').mp hr' with rfl | ⟨v, hv⟩
                · exact (mem_footprint_query_inr r' _ r').mpr (Or.inl rfl)
                · exact (mem_footprint_query_inr q _ r').mpr (Or.inr ⟨v, ih v (by omega) hv⟩)
              · rw [if_neg hc1]; intro r' hr'; simp at hr'
          have hvf := hcut _ hrl h1.1
          apply verifyFootprint_subset_allDomain sgn Q adv pk
          unfold verifyFootprint
          exact Finset.mem_biUnion.mpr ⟨forgery.message, mem_finsetUniv _,
            Finset.mem_biUnion.mpr ⟨forgery.signature, mem_finsetUniv _, hvf⟩⟩
        · intro _; simp

noncomputable def mergeH (D : Finset Query)
    (gH : (D.filter (fun q => (hMsgFrame q).isSome)) → BitVec 256)
    (gO : (D.filter (fun q => (hMsgFrame q).isNone)) → BitVec 256) : Hash :=
  fun q =>
    if (hMsgFrame q).isSome then
      extend (D.filter (fun q => (hMsgFrame q).isSome)) ∅ gH q
    else
      extend (D.filter (fun q => (hMsgFrame q).isNone)) ∅ gO q

theorem mergeH_of_not_isSome (D : Finset Query)
    (gH : (D.filter (fun q => (hMsgFrame q).isSome)) → BitVec 256)
    (gO : (D.filter (fun q => (hMsgFrame q).isNone)) → BitVec 256) {q : Query}
    (hq : ¬ (hMsgFrame q).isSome) :
    mergeH D gH gO q = extend (D.filter (fun q => (hMsgFrame q).isNone)) ∅ gO q := by
  unfold mergeH; rw [if_neg hq]

theorem tableDraw_split_H (D : Finset Query) :
    𝒮[tableDraw D >>= fun g => pure (extend D ∅ g)] =
      𝒮[tableDraw (D.filter (fun q => (hMsgFrame q).isSome)) >>= fun gH =>
        tableDraw (D.filter (fun q => (hMsgFrame q).isNone)) >>= fun gO =>
        pure (mergeH D gH gO)] := by
  classical
  set DH := D.filter (fun q => (hMsgFrame q).isSome)
  set DO := D.filter (fun q => (hMsgFrame q).isNone)
  let fwd : (D → BitVec 256) → (DH → BitVec 256) × (DO → BitVec 256) := fun g =>
    (fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩, fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)
  let bwd : (DH → BitVec 256) × (DO → BitVec 256) → (D → BitVec 256) := fun p q =>
    if h : (hMsgFrame q.1).isSome then p.1 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
    else p.2 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, by simpa using h⟩⟩
  have hbij : Function.Bijective fwd := by
    refine ⟨?_, ?_⟩
    · intro g1 g2 heq
      funext ⟨q, hq⟩
      by_cases hh : (hMsgFrame q).isSome
      · exact congrFun (Prod.mk.inj heq).1 ⟨q, Finset.mem_filter.mpr ⟨hq, hh⟩⟩
      · exact congrFun (Prod.mk.inj heq).2 ⟨q, Finset.mem_filter.mpr ⟨hq, by simpa using hh⟩⟩
    · intro p
      refine ⟨bwd p, Prod.ext ?_ ?_⟩
      · funext ⟨q, hq⟩; simp [fwd, bwd, (Finset.mem_filter.mp hq).2]
      · funext ⟨q, hq⟩
        have hn : ¬ (hMsgFrame q).isSome := by simpa using (Finset.mem_filter.mp hq).2
        simp [fwd, bwd, hn]
  have hext : ∀ g, extend D ∅ g = mergeH D (fwd g).1 (fwd g).2 := by
    intro g; funext q
    unfold mergeH extend
    by_cases hh : (hMsgFrame q).isSome
    · rw [if_pos hh]
      by_cases hq : q ∈ D
      · have hqH : q ∈ DH := Finset.mem_filter.mpr ⟨hq, hh⟩
        simp [hq, fwd]
        intro h; simp [h] at hh
      · have hqH : q ∉ DH := fun h => hq (Finset.mem_filter.mp h).1
        simp [hq, hqH]
    · rw [if_neg hh]
      by_cases hq : q ∈ D
      · have hqO : q ∈ DO := Finset.mem_filter.mpr ⟨hq, by simpa using hh⟩
        simp [hq, fwd]
        intro h; exact absurd (Option.isSome_iff_ne_none.mpr h) hh
      · have hqO : q ∉ DO := fun h => hq (Finset.mem_filter.mp h).1
        simp [hq, hqO]
  let e : (D → BitVec 256) ≃ (DH → BitVec 256) × (DO → BitVec 256) := Equiv.ofBijective fwd hbij
  have hcard : Fintype.card (D → BitVec 256) = Fintype.card (DH → BitVec 256) * Fintype.card (DO → BitVec 256) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hneH : ((Fintype.card (DH → BitVec 256) : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hneO : ((Fintype.card (DO → BitVec 256) : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply evalSPMF_ext
  intro h
  simp only [probOutput_bind_eq_tsum, probOutput_pure]
  have hL : ∀ g : D → BitVec 256, Pr[= g | tableDraw D] = ((Fintype.card (D → BitVec 256) : ℕ) : ℝ≥0∞)⁻¹ := by
    intro g; unfold tableDraw; simp only [probOutput_uniformSample]
  have hH1 : ∀ gH : DH → BitVec 256, Pr[= gH | tableDraw DH] = ((Fintype.card (DH → BitVec 256) : ℕ) : ℝ≥0∞)⁻¹ := by
    intro gH; unfold tableDraw; simp only [probOutput_uniformSample]
  have hO1 : ∀ gO : DO → BitVec 256, Pr[= gO | tableDraw DO] = ((Fintype.card (DO → BitVec 256) : ℕ) : ℝ≥0∞)⁻¹ := by
    intro gO; unfold tableDraw; simp only [probOutput_uniformSample]
  change (∑' x : D → BitVec 256, Pr[= x | tableDraw D] * if h = extend D ∅ x then 1 else 0) =
    ∑' x : DH → BitVec 256, Pr[= x | tableDraw DH] *
      ∑' x_1 : DO → BitVec 256, Pr[= x_1 | tableDraw DO] * if h = mergeH D x x_1 then 1 else 0
  simp_rw [hL, hH1, hO1]
  rw [← Equiv.tsum_eq e.symm]
  simp_rw [hext]
  have heinv : ∀ p : (DH → BitVec 256) × (DO → BitVec 256), fwd (e.symm p) = p := fun p => e.apply_symm_apply p
  simp_rw [heinv]
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun gH => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun gO => ?_
  rw [hcard, Nat.cast_mul, ENNReal.mul_inv (Or.inl hneH) (Or.inr hneO), mul_assoc]

theorem detachedWinSt_eq_factor {sgn : SignProg} (hI : SignIface sgn) (hCap : SignOutDetCap sgn)
    (Q : Nat) (adv : Adversary bgs4Sizes) :
    let D := allDomain sgn Q adv
    let DH := D.filter (fun q => (hMsgFrame q).isSome)
    𝒮[detachedWinSt sgn Q adv] =
      𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun prfMsg =>
        sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw =>
        sampleFn (List.finRange 208) ⟨0, by decide⟩ sampleL3Res >>= fun r =>
        tableDraw DH >>= fun gH =>
        initReveal D >>= fun v0 =>
        sampleRem D r [] (fun _ => none) v0 >>= fun p =>
        (simulateQ shared (detachedFinalPure sgn (extend DH ∅ gH) ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv)).run' ∅] := by
  intro D DH
  set DO := D.filter (fun q => (hMsgFrame q).isNone)
  have hSite : ∀ s : Site, s ∈ domSite D :=
    fun s => (mem_listSite _ s).mp (mem_listSite_allDomain sgn Q adv s)
  unfold detachedWinSt
  have h1 : 𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
      (simulateQ shared (detachedFinal sgn ω Q adv)).run' ∅] =
      𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
        tableDraw DH >>= fun gH =>
        (simulateQ shared (detachedFinalPure sgn (extend DH ∅ gH) ω Q adv)).run' ∅] := by
    apply evalSPMF_bind_congr' _; intro ω
    rw [shared_eager _ D (footprint_detachedFinal_subset_allDomain sgn ω Q adv) ∅]
    have hts := evalSPMF_bind_left (tableDraw_split_H D) (fun base => simulateQ (fixed base) (detachedFinal sgn ω Q adv))
    simp only [bind_assoc, pure_bind] at hts
    rw [hts]
    apply evalSPMF_bind_congr' _; intro gH
    rw [shared_eager _ DO (footprint_detachedFinalPure_subset sgn (extend DH ∅ gH) ω Q adv) ∅]
    apply evalSPMF_bind_congr' _; intro gO
    have hHagree : ∀ q, (hMsgFrame q).isSome → mergeH D gH gO q = extend DH ∅ gH q :=
      fun q hq => by unfold mergeH; rw [if_pos hq]
    rw [simulateQ_fixed_detachedFinal_eq_pure hI hCap hHagree]
    have hOagree : ∀ {α : Type} (p : OracleComp World α),
        footprint p ⊆ DO →
        simulateQ (fixed (mergeH D gH gO)) p = simulateQ (fixed (extend DO ∅ gO)) p := by
      intro α p hp
      refine simulateQ_fixed_congr_on_footprint p fun q hq => ?_
      have hqO : q ∈ DO := hp hq
      have hhn : ¬ (hMsgFrame q).isSome := by simpa using (Finset.mem_filter.mp hqO).2
      exact mergeH_of_not_isSome D gH gO hhn
    exact congrArg evalSPMF (hOagree _ (footprint_detachedFinalPure_subset sgn (extend DH ∅ gH) ω Q adv))
  rw [h1, evalSPMF_bind_left (sampleFullSecrets_factor D hSite)]
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr' _; intro prfMsg
  apply evalSPMF_bind_congr' _; intro wotsRaw
  apply evalSPMF_bind_congr' _; intro r
  have hsw1 : ∀ v0, 𝒮[sampleRem D r [] (fun _ => none) v0 >>= fun p =>
      tableDraw DH >>= fun gH =>
      (simulateQ shared (detachedFinalPure sgn (extend DH ∅ gH) ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv)).run' ∅] =
      𝒮[tableDraw DH >>= fun gH => sampleRem D r [] (fun _ => none) v0 >>= fun p =>
      (simulateQ shared (detachedFinalPure sgn (extend DH ∅ gH) ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv)).run' ∅] :=
    fun v0 => evalSPMF_bind_bind_swap _ _ _
  trans 𝒮[initReveal D >>= fun v0 => tableDraw DH >>= fun gH => sampleRem D r [] (fun _ => none) v0 >>= fun p =>
      (simulateQ shared (detachedFinalPure sgn (extend DH ∅ gH) ⟨p.1, p.2, prfMsg, wotsRaw⟩ Q adv)).run' ∅]
  · apply evalSPMF_bind_congr' _; intro v0; exact hsw1 v0
  · exact evalSPMF_bind_bind_swap _ _ _

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjO2

import ShrincsGolfCandidate.Bgs4.WidthRealDomain
import ShrincsGolfCandidate.Bgs4.WidthDetach
import ShrincsGolfCandidate.Bgs4.WidthTargets
import ShrincsGolfCandidate.Bgs4.WidthHonest
import ShrincsGolfCandidate.Bgs4.WidthFullSign

namespace ShrincsGolfCandidate.Bgs4.WidthDetach
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame
open Security.BgsOccupancy (hMsgCovered)
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
attribute [local irreducible] treehashM searchLoop bgsUnrank decodeHMsg encodeGoodHMsg extractHMsgFiber footprint tableDraw extend
open WidthFull
theorem footprint_bind_subset_union {α β : Type} (p : OracleComp World α)
    (k : α → OracleComp World β) (D : Finset Query)
    (hp : footprint p ⊆ D) (hk : ∀ x, footprint (k x) ⊆ D) :
    footprint (p >>= k) ⊆ D := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hk a
  | query_bind q f ih =>
    rw [bind_assoc]
    intro r hr
    cases q with
    | inl coin =>
      obtain ⟨v, hv⟩ := (mem_footprint_query_inl coin _ r).mp hr
      exact ih v (fun q' hq' => hp ((mem_footprint_query_inl coin f q').mpr ⟨v, hq'⟩)) hv
    | inr hq =>
      rcases (mem_footprint_query_inr hq _ r).mp hr with rfl | ⟨v, hv⟩
      · exact hp ((mem_footprint_query_inr r f r).mpr (Or.inl rfl))
      · exact ih v (fun q' hq' => hp ((mem_footprint_query_inr hq f q').mpr (Or.inr ⟨v, hq'⟩))) hv

theorem footprint_cut_mono {α : Type} (p : OracleComp HashSpec α) :
    ∀ {r1 r2 : Nat}, r1 ≤ r2 →
      footprint (liftM (cut (fun _ => 1) p r1) : OracleComp World _) ⊆
      footprint (liftM (cut (fun _ => 1) p r2) : OracleComp World _) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro _ _ _; simp [cut_pure]
  | query_bind q k ih =>
    intro r1 r2 hle
    rw [cut_query, cut_query]
    by_cases h1 : 1 ≤ r1
    · have h2 : 1 ≤ r2 := le_trans h1 hle
      rw [if_pos h1, if_pos h2]
      intro r hr
      change r ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>=
        fun v => liftM (cut (fun _ => 1) (k v) (r1 - 1))) at hr
      change r ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>=
        fun v => liftM (cut (fun _ => 1) (k v) (r2 - 1)))
      rcases (mem_footprint_query_inr q _ r).mp hr with rfl | ⟨v, hv⟩
      · exact (mem_footprint_query_inr r _ r).mpr (Or.inl rfl)
      · exact (mem_footprint_query_inr q _ r).mpr (Or.inr ⟨v, ih v (by omega) hv⟩)
    · rw [if_neg h1]
      intro r hr; simp at hr

theorem footprint_detachedRunHash_subset {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (p : OracleComp HashSpec α) :
    ∀ st, footprint (detachedRunHashRaw ω p st) ⊆ footprint (liftM p : OracleComp World α) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro st; simp [detachedRunHashRaw]
  | query_bind q k ih =>
    intro st
    change footprint (detachedQueryRaw ω st q >>= fun p => detachedRunHashRaw ω (k p.1) p.2) ⊆
      footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= fun v => liftM (k v))
    unfold detachedQueryRaw
    cases allowedAnsRaw ω st q with
    | some ans =>
      simp only [pure_bind]
      exact (ih ans st).trans (fun r hr => (mem_footprint_query_inr q _ r).mpr (Or.inr ⟨ans, hr⟩))
    | none =>
      simp only [bind_assoc, pure_bind]
      intro r hr
      rcases (mem_footprint_query_inr q _ r).mp hr with rfl | ⟨v, hv⟩
      · exact (mem_footprint_query_inr r _ r).mpr (Or.inl rfl)
      · exact (mem_footprint_query_inr q _ r).mpr (Or.inr ⟨v, ih v _ hv⟩)

theorem detachedInteract_rem_le {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (p : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ rem srem st r, r ∈ support (detachedInteractRaw ω p rem srem st) →
      ∀ a remAfter, r.1 = some (a, remAfter) → remAfter ≤ rem := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro rem srem st r hr a' remAfter h1
    simp only [detachedInteractRaw, OracleComp.construct_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; injection h1 with hp; rw [(Prod.mk.inj hp).2]
  | query_bind q k ih =>
    intro rem srem st r hr a' remAfter h1
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        change r ∈ support ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
          detachedInteractRaw ω (k x) rem srem st) at hr
        rw [mem_support_bind_iff] at hr
        rcases hr with ⟨x, _, hkx⟩
        exact ih x rem srem st r hkx a' remAfter h1
      | inr hq =>
        change r ∈ support (if rem = 0 then pure (none, st)
          else detachedQueryRaw ω st hq >>= fun p => detachedInteractRaw ω (k p.1) (rem - 1) srem p.2) at hr
        by_cases h0 : rem = 0
        · rw [if_pos h0, support_pure, Set.mem_singleton_iff] at hr
          subst hr; cases h1
        · rw [if_neg h0, mem_support_bind_iff] at hr
          rcases hr with ⟨p, _, hkp⟩
          exact le_trans (ih p.1 (rem - 1) srem p.2 r hkp a' remAfter h1) (Nat.sub_le _ _)
    | inr msg =>
      change r ∈ support (if rem = 0 ∨ srem = 0 then pure (none, st)
        else let p := signStepDetRaw ω st msg; detachedInteractRaw ω (k p.1) (rem - 1) (srem - 1) p.2) at hr
      by_cases h0 : rem = 0 ∨ srem = 0
      · rw [if_pos h0, support_pure, Set.mem_singleton_iff] at hr
        subst hr; cases h1
      · rw [if_neg h0] at hr
        exact le_trans (ih _ (rem - 1) (srem - 1) _ r hr a' remAfter h1) (Nat.sub_le _ _)

theorem footprint_detachedInteract_subset {α : Type} {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (p : OracleComp (World + SigningSpec bgs4Sizes) α) :
    ∀ rem srem st, footprint (detachedInteractRaw ω p rem srem st) ⊆ interactFootprint p rem := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem st; simp [detachedInteractRaw, interactFootprint]
  | query_bind q k ih =>
    intro rem srem st
    cases q with
    | inl qW =>
      cases qW with
      | inl coin =>
        change footprint ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x =>
            detachedInteractRaw ω (k x) rem srem st) ⊆
          (finsetUniv (unifSpec.Range coin)).biUnion (fun x => interactFootprint (k x) rem)
        intro r hr
        obtain ⟨x, hx⟩ := (mem_footprint_query_inl coin _ r).mp hr
        exact Finset.mem_biUnion.mpr ⟨x, mem_projected_finsetUniv x, ih x rem srem st hx⟩
      | inr hq =>
        change footprint (if rem = 0 then pure (none, st)
            else detachedQueryRaw ω st hq >>= fun p => detachedInteractRaw ω (k p.1) (rem - 1) srem p.2) ⊆
          (if rem = 0 then ∅
            else insert hq ((finsetUniv (BitVec 256)).biUnion (fun ans => interactFootprint (k ans) (rem - 1))))
        by_cases h0 : rem = 0
        · simp [h0]
        · rw [if_neg h0, if_neg h0]
          unfold detachedQueryRaw
          cases allowedAnsRaw ω st hq with
          | some ans =>
            simp only [pure_bind]
            intro r hr
            exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨ans, mem_projected_finsetUniv ans, ih ans (rem - 1) srem st hr⟩)
          | none =>
            simp only [bind_assoc, pure_bind]
            intro r hr
            rcases (mem_footprint_query_inr hq _ r).mp hr with rfl | ⟨v, hv⟩
            · exact Finset.mem_insert_self r _
            · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v, mem_projected_finsetUniv v, ih v (rem - 1) srem _ hv⟩)
    | inr msg =>
      change footprint (if rem = 0 ∨ srem = 0 then pure (none, st)
          else let p := signStepDetRaw ω st msg; detachedInteractRaw ω (k p.1) (rem - 1) (srem - 1) p.2) ⊆
        (if rem = 0 then ∅
          else (finsetUniv (Option (Bytes S_BYTES))).biUnion (fun osig => interactFootprint (k osig) (rem - 1)))
      by_cases h0 : rem = 0
      · simp [h0]
      · rw [if_neg h0]
        by_cases hs0 : srem = 0
        · simp [hs0]
        · rw [if_neg (by simp [h0, hs0])]
          intro r hr
          exact Finset.mem_biUnion.mpr ⟨(signStepDetRaw ω st msg).1, mem_projected_finsetUniv _, ih _ (rem - 1) (srem - 1) _ hr⟩

theorem footprint_bind_subset_support {α β : Type} (p : OracleComp World α)
    (k : α → OracleComp World β) (D : Finset Query)
    (hp : footprint p ⊆ D) (hk : ∀ x ∈ support p, footprint (k x) ⊆ D) :
    footprint (p >>= k) ⊆ D := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hk a (by simp)
  | query_bind q f ih =>
    rw [bind_assoc]
    intro r hr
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

theorem footprint_detachedGame_subset_projectedDomain {mFts mWots : Nat} (ω : FullSecrets mFts mWots)
    (Q : Nat) (adv : Adversary bgs4Sizes) :
    footprint (detachedGameRaw ω Q adv) ⊆ projectedDomain Q adv := by
  unfold detachedGameRaw
  set pk := nodeLo (ω.v.nv topRootSite)
  apply footprint_bind_subset_support
  · exact (footprint_detachedInteract_subset ω (adv pk) Q (min Q LIFETIME) initDetState).trans
      (interactFootprint_subset_projectedDomain Q adv pk)
  · intro ⟨res, st1⟩ hres
    cases res with
    | none => simp
    | some p =>
      rcases p with ⟨osig, remAfter⟩
      cases osig with
      | none => simp
      | some forgery =>
        dsimp only
        have hremLe : remAfter ≤ Q :=
          detachedInteract_rem_le ω (adv pk) Q (min Q LIFETIME) initDetState (some (some forgery, remAfter), st1) hres _ _ rfl
        split_ifs
        · simp
        · apply footprint_bind_subset_union
          · refine (footprint_detachedRunHash_subset ω _ st1).trans ?_
            refine (footprint_cut_mono _ hremLe).trans ?_
            intro q hq
            apply projectedVerifyFootprint_subset_projectedDomain Q adv pk
            unfold projectedVerifyFootprint
            exact Finset.mem_biUnion.mpr ⟨forgery.message, mem_projected_finsetUniv _,
              Finset.mem_biUnion.mpr ⟨forgery.signature, mem_projected_finsetUniv _, hq⟩⟩
          · intro _; simp

end ShrincsGolfCandidate.Bgs4.WidthDetach

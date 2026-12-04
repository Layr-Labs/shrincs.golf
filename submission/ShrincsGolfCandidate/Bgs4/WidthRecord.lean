import ShrincsGolfCandidate.Bgs4.WidthCoupleBase
import ShrincsGolfCandidate.Bgs4.WidthCountQuery

namespace ShrincsGolfCandidate.Bgs4.WidthCouple
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame
open WidthDetach WidthPending
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 500000

private theorem mark (u : Label) [d : Decidable (WidthEdges.short u)] :
    decide (WidthEdges.short u) = isShort u := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,isShort_spec]

private theorem parList_realizes {mF mW : Nat} (st : BlindState mF mW) (ω : FullSecrets mF mW)
    (s : Site) (xs : List Node) :
    (parentList st s xs).any (pendingHit ω) =
      (match firstUndisclosedIdx st.sd st.sw 0 (parents s) with
       | none => false
       | some (i,u) => xs[i]?.any fun x => same (isShort u) x (labelNode ω.v u)) := by
  unfold parentList
  cases firstUndisclosedIdx st.sd st.sw 0 (parents s) with
  | none => rfl
  | some p =>
    rcases p with ⟨i,u⟩; dsimp only
    cases xs[i]? with
    | none => rfl
    | some v => exact parent_hit ..

private theorem frame_realizes {mF mW : Nat} (st : BlindState mF mW) (ω : FullSecrets mF mW)
    (q : Query) (y : BitVec 256) (s : Site) (xs : List Node)
    (known : ∀ n, st.nvMap s=some n → ω.v.nv s=n) :
    let t:=recordFrame st q y s xs
    (t.badNonTag3 || t.pending.any (pendingHit ω)) =
      (((st.badNonTag3 || st.pending.any (pendingHit ω)) ||
        (parentList st s xs).any (pendingHit ω)) || outputHit s (ansNode y) (ω.v.nv s)) := by
  dsimp only
  unfold recordFrame
  cases hs : st.nvMap s with
  | none => simp only [List.any_append,output_hit]; ac_rfl
  | some n => simp only [List.any_append,known _ hs]; ac_rfl

private theorem parent_unknown {mF mW : Nat} {st : BlindState mF mW}
    (hi : BlindInv st) (s : Site) (xs : List Node) :
    ∀ g∈parentList st s xs,PendingUnsampled st g := by
  unfold parentList
  cases h:firstUndisclosedIdx st.sd st.sw 0 (parents s) with
  | none => simp
  | some v =>
    obtain ⟨i,u⟩:=v; dsimp only
    cases hd : xs[i]? with
    | none => simp
    | some v =>
      have hidden := (firstUndisclosedIdx_eq_some _ _ _ _ _ _ h).2.2.2.2
      cases u with
      | inl sd =>
        intro g hg
        have eq : g=.seed sd (nodeLo v) := List.mem_singleton.mp hg
        subst g
        exact Option.not_isSome_iff_eq_none.mp (fun h => hidden ((hi.hsv sd).mp h))
      | inr par =>
        apply WidthCount.site_unsampled
        exact Option.not_isSome_iff_eq_none.mp (fun h => hidden ((hi.hnv par).mp h))

theorem blindRecordBad_spec {mFts mWots : Nat} {st : BlindState mFts mWots}
    {detSt : DetState} {ωRest : FullSecrets mFts mWots} {q : Query} {y : BitVec 256}
    (hi : BlindInv st) (hd : DetDom st detSt (extend st ωRest))
    (hcacheNone : st.cache q = none)
    (hwotsTgt : ∀ w c nd, wotsFrame q = some (w, c, nd) → (st.wotsTgtMap w).isSome) :
    let st' := WidthPending.recordBad st q y
    let ω := extend st ωRest
    extend st' ωRest = ω ∧
    BlindInv st' ∧
    DetDom st' (recordBadDetRaw ω detSt q y) ω := by
  classical
  dsimp only
  set ω := extend st ωRest
  have hnotSeen : q ∉ detSt.seenCase2 := by
    intro hm; have := (hd.hseen q).mp hm; rw [hcacheNone] at this; cases this
  have hcacheSeen : ∀ q', q' ∈ q :: detSt.seenCase2 ↔ ((st.cache.cacheQuery q y) q').isSome = true := by
    intro q'
    by_cases he : q' = q
    · subst he; simp [QueryCache.cacheQuery]
    · simp only [List.mem_cons, he, false_or, hd.hseen q']
      simp [QueryCache.cacheQuery, Function.update_of_ne he]
  have hExt : extend (WidthPending.recordBad st q y) ωRest = ω := by
    unfold WidthPending.recordBad
    cases h : frame q with
    | some p => obtain ⟨s,xs⟩:=p; dsimp only; unfold recordFrame; cases st.nvMap s <;> rfl
    | none =>
      unfold blindRecordBad; simp only [h]; split_ifs
      · rfl
      · rfl
      · cases hMsgFrame q with
        | some _ => rfl
        | none => cases wotsFrame q with | some _ => rfl | none => rfl
  refine ⟨hExt, ?_, ?_⟩
  · -- BlindInv (WidthPending.recordBad st q y)
    have hmk : ∀ (bn : Bool) (pend : List PendingGuess) (t3 : List (BitVec 256)),
        (∀ g ∈ pend, PendingUnsampled st g) →
        BlindInv { st with cache := st.cache.cacheQuery q y, badNonTag3 := bn, pending := pend, tag3Ans := t3 } :=
      fun bn pend t3 hp => ⟨hi.hcons, hi.hsv, hi.hnv, hi.hrLo, hi.hftsSigned, hi.hwotsSigned, hi.hwotsRawPatch, hp⟩
    unfold WidthPending.recordBad
    cases h0 : frame q with
    | some p0 =>
      rcases p0 with ⟨s,xs⟩; dsimp only
      have hp : ∀ g ∈ parentList st s xs++st.pending, PendingUnsampled st g :=
        fun g hg => (List.mem_append.mp hg).elim (parent_unknown hi s xs g) (hi.hpending g)
      unfold recordFrame
      cases hn : st.nvMap s with
      | some v => exact hmk _ _ _ hp
      | none => exact hmk _ _ _ fun g hg =>
          (List.mem_append.mp hg).elim (WidthCount.site_unsampled hn _ _ g) (hp g)
    | none =>
      unfold blindRecordBad; simp only [h0]; split_ifs with h1 h2
      · apply hmk; intro g hg
        rcases List.mem_cons.mp hg with rfl | hrest
        · trivial
        · exact hi.hpending g hrest
      · apply hmk; intro g hg
        rcases List.mem_cons.mp hg with rfl | hrest
        · trivial
        · exact hi.hpending g hrest
      · cases h3 : hMsgFrame q with
        | some p3 =>
          rcases p3 with ⟨c, r, msg⟩; dsimp only
          apply hmk; intro g hg
          split_ifs at hg with hm
          · exact hi.hpending g hg
          · rcases List.mem_cons.mp hg with rfl | hrest
            · exact Option.not_isSome_iff_eq_none.mp (fun h => hm ((hi.hrLo msg).mp h))
            · exact hi.hpending g hrest
        | none =>
          cases h4 : wotsFrame q with
          | some p4 =>
            rcases p4 with ⟨w, c, nd⟩; dsimp only
            apply hmk; intro g hg
            split_ifs at hg with hsw
            · rcases List.mem_cons.mp hg with rfl | hrest
              · have hnd := not_disclosed_honestMsgSite hi.hcons hsw
                exact Option.not_isSome_iff_eq_none.mp (fun h => hnd ((hi.hnv (honestMsgSite w)).mp h))
              · exact hi.hpending g hrest
            · exact hi.hpending g hg
          | none => exact hmk _ _ _ hi.hpending
  · -- DetDom (WidthPending.recordBad st q y) (recordBadDetRaw ω detSt q y) ω
    unfold WidthPending.recordBad recordBadDetRaw
    rw [if_neg hnotSeen]; dsimp only
    cases h0 : frame q with
    | some p0 =>
      rcases p0 with ⟨s,xs⟩; dsimp only
      have unchanged (hq : ∀ p∈detSt.tag4Ans, st.badNonTag3=true ∨ ∃ tgt : ValidWots p.1.l.val,
          st.wotsTgtMap p.1=some tgt ∧ decodeWots p.1.l.val p.2≠some tgt.1) :
          ∀ p∈detSt.tag4Ans, (recordFrame st q y s xs).badNonTag3=true ∨ ∃ tgt : ValidWots p.1.l.val,
            (recordFrame st q y s xs).wotsTgtMap p.1=some tgt ∧ decodeWots p.1.l.val p.2≠some tgt.1 := by
        intro p hp
        unfold recordFrame
        cases st.nvMap s <;> dsimp only
        · exact hq p hp
        · rcases hq p hp with hb|ht
          · left; simp [hb]
          · exact Or.inr ht
      have good : ∀ n, st.nvMap s=some n → ω.v.nv s=n := fun n he => by simp [ω,extend,he]
      refine ⟨?_,?_,?_,?_,?_,?_,?_,unchanged hd.htag4⟩
      all_goals try first | (unfold recordFrame; cases st.nvMap s <;> exact hd.hsd) |
        (unfold recordFrame; cases st.nvMap s <;> exact hd.hsw) |
        (unfold recordFrame; cases st.nvMap s <;> exact hd.hsm) |
        (unfold recordFrame; cases st.nvMap s <;> exact hd.hlog) |
        (unfold recordFrame; cases st.nvMap s <;> exact hcacheSeen) |
        (unfold recordFrame; cases st.nvMap s <;> exact hd.htag3)
      intro hb
      rw [frame_realizes st ω q y s xs good,parList_realizes,←hd.hsd,←hd.hsw]
      simp only [mark] at hb
      rcases Bool.or_eq_true_iff.mp hb with hprev|hout
      · apply Bool.or_eq_true_iff.mpr; left
        exact (Bool.or_eq_true_iff.mp hprev).elim (fun h=>Bool.or_eq_true_iff.mpr (Or.inl (hd.hbad h)))
          (fun h=>Bool.or_eq_true_iff.mpr (Or.inr h))
      · exact Bool.or_eq_true_iff.mpr (Or.inr hout)
    | none =>
      unfold blindRecordBad; simp only [h0]; split_ifs with h1 h2
      · refine ⟨hd.hsd, hd.hsw, hd.hsm, hd.hlog, hcacheSeen, ?_, hd.htag3, hd.htag4⟩
        intro hbad
        rcases Bool.or_eq_true_iff.mp hbad with hprev | hsk
        · rcases Bool.or_eq_true_iff.mp (hd.hbad hprev) with hnt | hpe
          · simp [hnt]
          · obtain ⟨g, hg, hgh⟩ := List.any_eq_true.mp hpe
            simp only [Bool.or_eq_true]; right
            exact List.any_eq_true.mpr ⟨g, List.mem_cons_of_mem _ hg, hgh⟩
        · have heq := of_decide_eq_true hsk
          simp only [Bool.or_eq_true]; right
          exact List.any_eq_true.mpr ⟨PendingGuess.skSeed (extractSkSeed q), List.mem_cons_self, by simp [pendingHit, heq]⟩
      · refine ⟨hd.hsd, hd.hsw, hd.hsm, hd.hlog, hcacheSeen, ?_, hd.htag3, hd.htag4⟩
        intro hbad
        rcases Bool.or_eq_true_iff.mp hbad with hprev | hsk
        · rcases Bool.or_eq_true_iff.mp (hd.hbad hprev) with hnt | hpe
          · simp [hnt]
          · obtain ⟨g, hg, hgh⟩ := List.any_eq_true.mp hpe
            simp only [Bool.or_eq_true]; right
            exact List.any_eq_true.mpr ⟨g, List.mem_cons_of_mem _ hg, hgh⟩
        · have heq := of_decide_eq_true hsk
          simp only [Bool.or_eq_true]; right
          exact List.any_eq_true.mpr ⟨PendingGuess.skPrf (extractSkPrf q), List.mem_cons_self, by simp [pendingHit, heq]⟩
      · cases h3 : hMsgFrame q with
        | some p3 =>
          rcases p3 with ⟨c, r, msg⟩; dsimp only
          refine ⟨hd.hsd, hd.hsw, hd.hsm, hd.hlog, hcacheSeen, ?_, ?_, hd.htag4⟩
          · intro hbad
            rcases Bool.or_eq_true_iff.mp hbad with hprev | h3b
            · rcases Bool.or_eq_true_iff.mp (hd.hbad hprev) with hnt | hpe
              · simp [hnt]
              · obtain ⟨g, hg, hgh⟩ := List.any_eq_true.mp hpe
                have hg' : g ∈ (if msg ∉ st.signedMsgs then PendingGuess.rLo msg r :: st.pending else st.pending) := by
                  split_ifs
                  · exact hg
                  · exact List.mem_cons_of_mem _ hg
                simp only [Bool.or_eq_true]; right
                exact List.any_eq_true.mpr ⟨g, hg', hgh⟩
            · obtain ⟨hm, hr⟩ := of_decide_eq_true h3b
              rw [hd.hsm] at hm
              simp only [Bool.or_eq_true]; right
              exact List.any_eq_true.mpr ⟨PendingGuess.rLo msg r, by rw [if_pos hm]; exact List.mem_cons_self, by simp [pendingHit, hr]⟩
          · intro y' hy'
            rcases List.mem_cons.mp hy' with rfl | hrest
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hd.htag3 y' hrest)
        | none =>
          cases h4 : wotsFrame q with
          | some p4 =>
            rcases p4 with ⟨w, c, nd⟩; dsimp only
            obtain ⟨tgt, htgt⟩ := Option.isSome_iff_exists.mp (hwotsTgt w c nd h4)
            refine ⟨hd.hsd, hd.hsw, hd.hsm, hd.hlog, hcacheSeen, ?_, hd.htag3, ?_⟩
            · intro hbad
              rcases Bool.or_eq_true_iff.mp hbad with hprev | h4b
              · rcases Bool.or_eq_true_iff.mp (hd.hbad hprev) with hnt | hpe
                · simp [hnt]
                · obtain ⟨g, hg, hgh⟩ := List.any_eq_true.mp hpe
                  have hg' : g ∈ (if st.sw w = none then PendingGuess.site (honestMsgSite w) nd :: st.pending else st.pending) := by
                    split_ifs
                    · exact List.mem_cons_of_mem _ hg
                    · exact hg
                  simp only [Bool.or_eq_true]; right
                  exact List.any_eq_true.mpr ⟨g, hg', hgh⟩
              · obtain ⟨hsw, hnd⟩ := of_decide_eq_true h4b
                rw [hd.hsw] at hsw
                simp only [Bool.or_eq_true]; right
                exact List.any_eq_true.mpr ⟨PendingGuess.site (honestMsgSite w) nd, by rw [if_pos hsw]; exact List.mem_cons_self,
                  by simp [pendingHit, hnd]⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hrest
              · by_cases hdec : decodeWots w.l.val y = some tgt.1
                · exact Or.inl (by simp [htgt, hdec])
                · exact Or.inr ⟨tgt, htgt, hdec⟩
              · rcases hd.htag4 p hrest with hnt | hne
                · exact Or.inl (by simp [hnt])
                · exact Or.inr hne
          | none =>
            exact ⟨hd.hsd, hd.hsw, hd.hsm, hd.hlog, hcacheSeen, hd.hbad, hd.htag3, hd.htag4⟩


end ShrincsGolfCandidate.Bgs4.WidthCouple
#print axioms ShrincsGolfCandidate.Bgs4.WidthCouple.blindRecordBad_spec

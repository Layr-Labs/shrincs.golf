-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.RedDetDef
import ShrincsGolfCandidate.S2795.RedSignPlant

/-!
# One hash call: planted hash against detached answer (`RedDetCall.lean`)

`open_ans`: an open call gets the answer of the planted hash. `closed_ans`: any other call gets the answer of the random oracle, or it is bad.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- The signer asks for no counter after the one that it uses. -/
theorem readsFrom_le {β : Type} {dec : BitVec 256 → Option β} {ok : β → Bool} {f : Nat → BitVec 256} {x : Nat × β} {fuel k n : Nat}
    (h : searchV dec ok f fuel 0 k = some x) (hr : ReadsFrom dec ok f n 0 k) : n ≤ x.1 := by
  obtain ⟨m, -, e, -, -, -, h4⟩ := searchV_some h
  by_contra hc
  exact h4 n (by omega) hr

section
variable {w : Plant} {pa : PrfTab} {pm : MsgTab} {raw : CtrTab} (hpa : pa ∈ support (prfGiven w)) (base : Hash) (sd : List GoodDigest) (sw : Words)
include hpa

theorem siteAgrees_tab : SiteAgrees (planted w.key (w.tab pa pm raw) base) w.vals := by
  have := planted_site w.key (w.tab pa pm raw) base
  rwa [Plant.tab_vals hpa] at this

theorem starts_tab : Starts (planted w.key (w.tab pa pm raw) base) (skSeedOf w.key) w.vals := by
  have := starts_planted w.key (w.tab pa pm raw) base
  rwa [Plant.tab_vals hpa] at this

theorem leafWord_tab : leafWord (planted w.key (w.tab pa pm raw) base) w.vals = wordsOf raw := by
  have := leafWord_planted w.key (w.tab pa pm raw) base
  rwa [Plant.tab_vals hpa] at this

theorem open_ans {q : Query} {a : BitVec 256} (h : openAns w.vals raw sd sw q = some a) :
    planted w.key (w.tab pa pm raw) base q = a ∧ ((∀ f x, sw f = some x → ∃ y, wordsOf raw f = some y) → OpenCall w.vals (wordsOf raw) sd sw q) := by
  have hs := siteAgrees_tab (pm := pm) (raw := raw) hpa base
  unfold openAns at h
  rcases h1 : frame q with _ | ⟨s, xs⟩
  · rw [h1] at h; dsimp only at h
    rcases h2 : repFrame q with _ | ⟨s, i, x⟩
    · rw [h2] at h; dsimp only at h
      rcases h3 : wotsFrame q with _ | ⟨f, c, lt, rt⟩
      · rw [h3] at h; cases h
      · rw [h3] at h; dsimp only at h
        split_ifs at h with hc
        obtain ⟨c1, c2, c3⟩ := hc
        obtain ⟨rfl, hc24⟩ := wotsQuery_of_wotsFrame h3
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj c2
        constructor
        · have := planted_wots w.key (w.tab pa pm raw) base (w := f) (c := c) c3
          rw [Plant.tab_vals hpa] at this
          exact this.trans (Option.some.inj h)
        · intro hw
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 c1
          obtain ⟨y, hy⟩ := hw f x hx
          exact .wots f c y c1 hy (readsFrom_le hy c3.2)
    · rw [h2] at h; dsimp only at h
      split_ifs at h with hc
      obtain ⟨rfl, hi⟩ := siteRepQuery_of_repFrame h2
      rw [hc.1]
      exact ⟨(hs.rep s i hi).trans (Option.some.inj h), fun _ => .rep s i hi hc.2⟩
  · rw [h1] at h; dsimp only at h
    split_ifs at h with hc
    rw [(siteQuery_of_frame h1).1, hc.1]
    exact ⟨(hs.site s).trans (Option.some.inj h), fun _ => .site s hc.2⟩

theorem closed_ans {q : Query} (h : openAns w.vals raw sd sw q = none) (T : Words) :
    planted w.key (w.tab pa pm raw) base q = base q ∨ ∀ y, queryBad T sd sw q y w := by
  have hv := Plant.tab_vals hpa pm raw
  unfold openAns at h
  unfold queryBad
  rcases h1 : frame q with _ | ⟨s, xs⟩
  · rw [h1] at h; dsimp only at h ⊢
    rcases h2 : repFrame q with _ | ⟨s, i, x⟩
    · rw [h2] at h; dsimp only at h ⊢
      rcases h4 : prfAny q with _ | ⟨k, c⟩
      · rcases h5 : prfMsgFrame q with _ | ⟨k, m⟩
        · rcases h3 : wotsFrame q with _ | ⟨f, c, lt, rt⟩
          · refine .inl (planted_fresh _ _ _ h1 h2 ?_ (fun m e => ?_) h3)
            · rcases h6 : prfFrame (skSeedOf w.key) q with _ | c
              · rfl
              · rw [prfAny_of_prfFrame h6] at h4; cases h4
            · rw [e, prfMsgFrame_wirePrfMsg] at h5; cases h5
          · rw [h3] at h; dsimp only at h ⊢
            obtain ⟨rfl, hc24⟩ := wotsQuery_of_wotsFrame h3
            by_cases hp : (lt, rt) = msgPair w.vals f ∧ Reads f.l.val (rawOf raw f) c
            · refine .inr fun y => .inl ⟨?_, hp.1⟩
              by_contra hn
              rw [if_pos ⟨Option.isSome_iff_ne_none.2 hn, hp⟩] at h; cases h
            · refine .inl (planted_wots_other _ _ _ hc24 ?_)
              rw [hv]; exact hp
        · dsimp only
          by_cases hk : skPrfOf w.key = k
          · exact .inr fun _ => hk
          · refine .inl (planted_other _ _ _ fun j hj => ?_)
            have e := wirePrfMsg_of_prfMsgFrame h5
            have ht := (queryTag_keyLoc hj).symm.trans (queryTag_of_prfMsgFrame h5)
            cases j <;> first | (dsimp only [keyTag] at ht; exact absurd ht (by decide)) | skip
            exact hk (wirePrfMsg_inj ((Option.some.inj hj).trans e)).1
      · dsimp only
        by_cases hk : skSeedOf w.key = k
        · exact .inr fun _ => hk
        · refine .inl (planted_other _ _ _ fun j hj => ?_)
          have e := (decodeBy_spec h4).2
          have ht := (queryTag_keyLoc hj).symm.trans ((congrArg queryTag e.symm).trans (queryTag_prfQuery _ _))
          cases j <;> first | (dsimp only [keyTag] at ht; exact absurd ht (by decide)) | skip
          exact hk (prfQuery_inj ((Option.some.inj hj).trans e.symm)).1
    · rw [h2] at h; dsimp only at h ⊢
      by_cases hx : x = callAns w.vals s i
      · refine .inr fun _ => ⟨fun hd => ?_, hx⟩
        rw [if_pos ⟨hx, hd⟩] at h; cases h
      · refine .inl (planted_rep _ _ _ h2 ?_)
        rw [hv]; exact hx
  · rw [h1] at h; dsimp only at h ⊢
    by_cases hx : xs = (parents s).map (labelNode w.vals)
    · refine .inr fun y => .inl ⟨?_, fun i u hi _ => ?_⟩
      · by_contra hd; push Not at hd
        rw [if_pos ⟨hx, hd⟩] at h; cases h
      · rw [hx, List.getElem?_map, hi]; rfl
    · refine .inl (planted_frame _ _ _ h1 ?_)
      rw [hv]; exact hx
end

end ShrincsGolfCandidate.S2795.Red

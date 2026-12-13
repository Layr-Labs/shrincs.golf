import ShrincsGolfCandidate.Match.SmProduct

namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open SpikeJ.Real (memo memo_none memo_some)
open J3 (checkFlag)
open scoped ENNReal
open Classical
noncomputable section

theorem sources (g : MergeGroup) (s : SynLane) :
    (g.site (synIdx s)).sources =
      some (g.site (idx (synEndpoints s).1),g.site (idx (synEndpoints s).2)) := by
  rw [g.sources_site]
  cases s <;> rfl

theorem sources_inv {u a b : Site} (h : u.sources = some (a,b)) :
    ∃ g : MergeGroup, ∃ s, u = g.site (synIdx s) ∧
      a = g.site (idx (synEndpoints s).1) ∧ b = g.site (idx (synEndpoints s).2) := by
  have hv : u.virtual = true := by
    unfold Site.sources at h
    split at h
    · assumption
    · cases h
  obtain ⟨hs,-⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨j,hj⟩ := u.shared_index hs
  generalize u.group hs = g at hj
  subst u
  rw [g.virtual_site, decide_eq_true_eq] at hv
  obtain ⟨s,rfl⟩ := (by decide : ∀ j : Fin 8, j.val < 3 → ∃ s, synIdx s = j) j hv
  rw [sources] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨g,s,rfl,rfl,rfl⟩

theorem syn_iff (w : Plant) (sd : List GoodDigest) {xs : List Check} (hc : Consistent xs) :
    Red.SynHit w xs ↔ ∃ i, J8.SynHit (spec w i) (states sd xs i).ans := by
  constructor
  · rintro ⟨u,a,b,tp,hs,c,hc',d,hd,ea,eb,ht⟩
    obtain ⟨g,s,rfl,rfl,rfl⟩ := sources_inv hs
    rw [g.lane_site] at ht
    exact ⟨(g,tp),s,_,_,(ans_iff hc sd _ _ _).mpr ⟨c,hc',ea,rfl⟩,
      (ans_iff hc sd _ _ _).mpr ⟨d,hd,eb,rfl⟩,ht⟩
  · rintro ⟨i,s,x,y,hx,hy,ht⟩
    obtain ⟨c,hc',ea,rfl⟩ := (ans_iff hc sd _ _ _).mp hx
    obtain ⟨d,hd,eb,rfl⟩ := (ans_iff hc sd _ _ _).mp hy
    refine ⟨_,_,_,i.2,sources i.1 s,c,hc',d,hd,ea,eb,?_⟩
    rw [i.1.lane_site]
    exact ht

theorem output_addr (w : Plant) (raw : CtrTab) (i : Key) (v : RawLane) (y : BitVec 256) :
    J3.Output w raw (addr i v) y ↔
      (spec w i).rawOut v y = (spec w i).rawTarget v := by
  rw [J3.Output, frame_addr]
  change ((i.1.site (idx v)).dbl = false ∧ siteRed (i.1.site (idx v)) y = _) ↔ _
  rw [(raw_site_spec _ _ (idx_ge v)).2, and_iff_right (by rfl)]
  rfl

theorem raw_iff (w : Plant) (raw : CtrTab) (sd : List GoodDigest)
    {xs : List Check} (hc : Consistent xs) :
    (∃ c ∈ xs, Physical c.2.2.1 ∧ J3.Output w raw c.2.2.1 c.2.2.2) ↔
      ∃ i, RawHit (spec w i) (states sd xs i).ans := by
  constructor
  · rintro ⟨c,hc',⟨i,v,e⟩,ho⟩
    rw [e,output_addr] at ho
    exact ⟨i,v,_,(ans_iff hc sd i v _).mpr ⟨c,hc',e,rfl⟩,ho⟩
  · rintro ⟨i,v,y,hy,ht⟩
    obtain ⟨c,hc',e,rfl⟩ := (ans_iff hc sd _ _ _).mp hy
    refine ⟨c,hc',⟨i,v,e⟩,?_⟩
    rw [e, output_addr]; exact ht

theorem rep_plain (w : Plant) (xs : List Check) : RepHit w xs ↔ RepHit w (plain xs) := by
  refine ⟨?_, fun h => h.mono (fun _ hc => (List.mem_filter.mp hc).1)⟩
  rintro ⟨m,c,hc,e,h⟩
  refine ⟨m,c,List.mem_filter.mpr ⟨hc,decide_eq_true ?_⟩,e, h.imp_right ?_⟩
  · rintro ⟨i,v,eq⟩
    unfold repFirstStep at e
    rw [eq,frame_addr] at e
    cases e
  · rintro ⟨d,hd,hl,ht⟩
    refine ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true ?_⟩,hl,ht⟩
    rintro ⟨i,v,eq⟩
    rw [eq, PkACD.leafFrame_of_frame (by rw [frame_addr]; rfl)] at hl
    cases hl

theorem chain_plain (w : Plant) (raw : CtrTab) (xs : List Check) :
    chainStateOf (plain xs) = chainStateOf xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    by_cases h : Physical c.2.2.1
    · have hstage : rootStage c.2.2.1 = none := by
        obtain ⟨i,v,e⟩ := h
        apply Option.eq_none_iff_forall_ne_some.mpr
        intro k hk
        have hf := (rootStage_price w raw hk).2.1
        rw [e,frame_addr] at hf; cases hf
      rw [show plain (c::xs) = plain xs by simp [plain,h], ih]; simp only [chainStateOf,hstage]
    · rw [show plain (c::xs) = c::plain xs by simp [plain,h]]; simp only [chainStateOf,ih]

def billed (w : Plant) (raw : CtrTab) (xs : List Check) :=
  outOrRepOrPkChecks w raw xs ∨ Red.SynHit w xs

theorem billed_nil (w : Plant) (raw : CtrTab) : ¬ billed w raw [] := by
  simp [billed, outOrRepOrPkChecks_nil, Red.SynHit]

theorem extracted (w : Plant) (raw : CtrTab) (st : DetSt) :
    ((Struck w raw st ∨ RootHit w st.checks) ∨ Red.SynHit w st.checks) ↔
      billed w raw st.checks ∨ guessChecks w st.checks := by
  rw [struck_split_j8, billed, outOrRepOrPkChecks]
  tauto

theorem billed_iff (w : Plant) (raw : CtrTab) (sd : List GoodDigest)
    {xs : List Check} (hc : Consistent xs) :
    billed w raw xs ↔ outOrRepOrPkChecks w raw (plain xs) ∨
      AnyGroupHit (spec w) (states sd xs) := by
  have ho : J3.outputChecks w raw xs ↔ J3.outputChecks w raw (plain xs) ∨
      ∃ i, RawHit (spec w i) (states sd xs i).ans := by
    rw [← raw_iff w raw sd hc]
    constructor
    · rintro ⟨c,hc',h⟩
      by_cases hp : Physical c.2.2.1
      · exact .inr ⟨c,hc',hp,h⟩
      · exact .inl ⟨c,List.mem_filter.mpr ⟨hc',decide_eq_true hp⟩,h⟩
    · rintro (⟨c,hc',h⟩ | ⟨c,hc',-,h⟩)
      · exact ⟨c,(List.mem_filter.mp hc').1,h⟩
      · exact ⟨c,hc',h⟩
  unfold billed outOrRepOrPkChecks outOrRepChecks RootHit AnyGroupHit GroupHit
  rw [ho,rep_plain w xs,chain_plain w raw xs,syn_iff w sd hc,exists_or]
  exact (by tauto : ∀ a b c d e : Prop, (((a ∨ b) ∨ c) ∨ d) ∨ e ↔ ((a ∨ c) ∨ d) ∨ (b ∨ e)) _ _ _ _ _

theorem weight_zero (w : Plant) (raw : CtrTab) {xs : List Check} (hc : Consistent xs)
    (hb : billed w raw xs) : weight w raw xs = 0 := by
  rcases (billed_iff w raw [] hc).mp hb with (h | h) | ⟨i,hi⟩
  · rw [weight,repPkWeight,repWeight,if_pos h,zero_mul,zero_mul]
  · unfold RootHit at h; rw [weight,repPkWeight,rootWeight,PkChain.pkWeight,if_pos h,mul_zero,zero_mul]
  · unfold weight allMergeWeight
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [mergeWeight,if_pos hi]),mul_zero]

theorem flagged_step (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (hv : Valid st.sd st.checks)
    (q : Query) (hd : hMsgFrameM q = none) (hm : memo st q = none)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    priceR1 w st q + sv * (weight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (billed w raw) st q y then 0
        else weight w raw (st.record (wordsOf w.sr raw) q y).checks) := by
  refine (weight_step w raw hh hc st hv q hd hm sv hsv).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (expectedValue_mono _ fun y => ?_)))
  split
  · rename_i hflag
    rw [record_fresh st _ hd hm]
    exact (weight_zero w raw (hv.cons _ (memo_none hm) y).consistent
      (of_decide_eq_true hflag).2).le
  · exact le_rfl

/-- Only tests completed by this call can cause a first hit. -/
def completed (sp : GroupSpec Node) (a : GroupState) (v : RawLane) (y : BitVec 256) :=
  sp.rawOut v y = sp.rawTarget v ∨ ∃ s ∈ newSyns a.queried v, ∃ x z,
    (a.query v y).ans (synEndpoints s).1 = some x ∧
    (a.query v y).ans (synEndpoints s).2 = some z ∧ sp.synOut s x z = sp.synTarget s

theorem completed_iff (sp : GroupSpec Node) (a : GroupState) (v : RawLane) (y : BitVec 256)
    (hf : a.ans v = none) (hn : ¬ GroupHit sp a.ans) :
    GroupHit sp (a.query v y).ans ↔ completed sp a v y := by
  constructor
  · rintro (⟨u,z,hu,h⟩ | ⟨s,x,z,hx,hz,h⟩)
    · by_cases e : u = v
      · subst u; simp only [GroupState.query, Function.update_self, Option.some.injEq] at hu
        subst z; exact .inl h
      · simp only [GroupState.query, Function.update_of_ne e] at hu
        exact (hn (.inl ⟨u,z,hu,h⟩)).elim
    · have hready : s ∈ synReady (a.query v y).queried :=
        mem_synReady.mpr ⟨by simp [GroupState.queried,hx], by simp [GroupState.queried,hz]⟩
      have nv := GroupState.not_mem_queried_of_none hf
      rw [GroupState.queried_query, synReady_insert nv, Finset.mem_union] at hready
      refine .inr ⟨s,hready.resolve_left ?_,x,z,hx,hz,h⟩
      intro hold
      obtain ⟨h1,h2⟩ := mem_synReady.mp hold
      have e1 : (synEndpoints s).1 ≠ v := fun e => nv (e ▸ h1)
      have e2 : (synEndpoints s).2 ≠ v := fun e => nv (e ▸ h2)
      simp only [GroupState.query, Function.update_of_ne e1] at hx
      simp only [GroupState.query, Function.update_of_ne e2] at hz
      exact hn (.inr ⟨s,x,z,hx,hz,h⟩)
  · rintro (h | ⟨s,-,h⟩)
    · exact .inl ⟨v,y,by simp [GroupState.query],h⟩
    · exact .inr ⟨s,h⟩

theorem shared_flag (w : Plant) (raw : CtrTab) (st : DetSt) (hv : Valid st.sd st.checks)
    (i : Key) (v : RawLane) (hm : memo st (addr i v) = none) (y : BitVec 256) :
    checkFlag w raw (billed w raw) st (addr i v) y = true ↔
      ¬ billed w raw st.checks ∧ completed (spec w i) (states st.sd st.checks i) v y := by
  rw [checkFlag, decide_eq_true_eq]
  refine and_congr_right fun hn => ?_
  have h0 := mt (billed_iff w raw st.sd hv.consistent).mpr hn
  rw [billed_iff w raw st.sd (hv.cons _ (memo_none hm) y).consistent, plain_shared, states_cons,
    or_iff_right (fun h => h0 (.inl h)),
    ← completed_iff _ _ _ _ hm (fun h => h0 (.inr ⟨i,h⟩))]
  constructor
  · rintro ⟨j,hj⟩
    by_cases he : j = i
    · subst j; rw [Function.update_self] at hj; exact hj
    · rw [Function.update_of_ne he] at hj
      exact (h0 (.inr ⟨j,hj⟩)).elim
  · intro h
    exact ⟨i,by rw [Function.update_self]; exact h⟩

end
end ShrincsGolfCandidate.J8.Shared

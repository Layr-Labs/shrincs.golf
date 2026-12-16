-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.BudFRun

/-!
# Every message gets a signature (`BudF.lean`)

`caps_le`: on a uniform table, for a fixed key, the chance that some message gets no signature, or another one than from the signer without
caps, is at most `2^-146`. `sign_fail_le_proof` is the completeness part; `Budgets.lean` uses it with `signsAll` and `eval_signsAll`.
-/

namespace ShrincsGolfCandidate.S2795.BudF

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Red ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open scoped BigOperators ENNReal

attribute [local instance 10] Classical.propDecidable

/-- All digest and counter queries. -/
def hiQ : (RVal × Message) ⊕ (WotsLeaf × Fin (2 ^ 24) × Node × Node) → Query
  | .inl x => wireHMsg x.1 x.2
  | .inr x => wotsQuery x.1 x.2.1.val x.2.2.1 x.2.2.2

theorem hiQ_finite : (Set.range hiQ).Finite := by
  have := finite_wotsLeaf
  exact Set.finite_range _

noncomputable def Qhi : Finset Query := hiQ_finite.toFinset

theorem mem_hmsg (r : RVal) (m : Message) : wireHMsg r m ∈ Qhi := (Set.Finite.mem_toFinset _).2 ⟨.inl (r, m), rfl⟩
theorem mem_wots (w : WotsLeaf) (c : Nat) (x y : Node) : wotsQuery w c x y ∈ Qhi :=
  (Set.Finite.mem_toFinset _).2 ⟨.inr (w, ⟨c % 2 ^ 24, Nat.mod_lt _ (Nat.two_pow_pos 24)⟩, x, y), wotsQuery_mod w c x y⟩

theorem queryTag_wots (w : WotsLeaf) (c : Nat) (x y : Node) : queryTag (wotsQuery w c x y) = TAG_H_WOTS := queryTag_wireHWots _ _ _ _ _ _

theorem rAt_inj {r : RVal} {i j : Nat} (hi : i < 2 ^ 26) (hj : j < 2 ^ 26) (h : rAt r i = rAt r j) : i = j := by
  have h1 : BitVec.ofNat R_BITS i = BitVec.ofNat R_BITS j := by unfold rAt at h; exact (BitVec.add_right_inj r).1 h
  have h2 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h2
  have : 2 ^ 26 ≤ 2 ^ R_BITS := Nat.pow_le_pow_right (by decide) (by decide)
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2

/-- The circuit reads only circuit and PRF queries. -/
theorem siteAgrees_of {h h0 : Hash} {v : CircuitVals} (ha : SiteAgrees h0 v) (e : ∀ q, queryTag q < 3 → h q = h0 q) : SiteAgrees h v where
  site s := by rw [e _ (by unfold canonicalQuery; rw [queryTag_siteQuery]; decide)]; exact ha.site s
  rep s i hi := by rw [e _ (by rw [queryTag_siteRepQuery]; decide)]; exact ha.rep s i hi

theorem starts_of {h h0 : Hash} {sk : BitVec 128} {v : CircuitVals} (hs : Starts h0 sk v) (e : ∀ q, queryTag q < 3 → h q = h0 q) : Starts h sk v where
  tree l tree lf ci := by
    rw [hs.tree l tree lf ci]
    unfold prfStarts coefsAt
    simp only [fun l t g c => e (wirePrfHt l t g c sk) (by unfold wirePrfHt; rw [queryTag_wirePrf]; decide)]
  guard pos o x := by
    rw [hs.guard pos o x]
    unfold prfGuards
    rw [e _ (by unfold wireBgsPrf; rw [queryTag_wirePrf]; decide)]

section
variable (D : Finset Query) (hD : Qhi ⊆ D) (sk : SecretKey) (v : CircuitVals) (r0 : Message → RVal)

/-- Places of the searches and trials for the circuit `v` and the first salts `r0`. -/
def placesOf : Places D where
  pw w c := ⟨wotsQuery w c (msgPair v w).1 (msgPair v w).2, hD (mem_wots _ _ _ _)⟩
  pm m i := ⟨wireHMsg (rAt (r0 m) i) m, hD (mem_hmsg _ _)⟩
  tw := auth0CarryOf v
  t3 := l3CarryOf v
  pw_inj hc hc' e := by
    obtain ⟨a, b, -⟩ := wotsQuery_inj hc hc' (congrArg Subtype.val e); exact ⟨a, b⟩
  pm_inj hi hj e := rAt_inj hi hj (wireHMsg_inj (congrArg Subtype.val e)).1
  ne m i w c e := by
    have h := congrArg queryTag (congrArg Subtype.val e)
    dsimp only at h
    rw [queryTag_wireHMsg, queryTag_wots] at h
    exact absurd h (by decide)
  tw_lt := auth0CarryOf_lt v
  t3_lt := l3CarryOf_lt v

/-- On a hash that has the circuit `v` and the answers `g`, a lost or changed signature means a full cap or no good trial. -/
theorem bad_of {h : Hash} {g : D → BitVec 256} (ha : SiteAgrees h v) (hst : Starts h (skSeedOf sk) v) (hr : ∀ m, saltOf h sk m = r0 m)
    (hg : ∀ q (hq : q ∈ D), ¬ queryTag q < 3 → h q = g ⟨q, hq⟩) (m : Message)
    (hb : evalWithAnswerFn h (signIdeal sk m) = none ∨ evalWithAnswerFn h (signIdeal sk m) ≠ evalWithAnswerFn h (signPlain sk m)) :
    (placesOf D hD v r0).Cap m g ∨ (placesOf D hD v r0).NoGood m g := by
  have hW : ∀ w, leafWord h v w = none ↔ (placesOf D hD v r0).Fail g w := fun w => by
    unfold leafWord Places.Fail
    rw [searchV_none, Places.wq, List.map_map]
    rw [List.map_congr_left fun c _ => hg _ (hD (mem_wots w c _ _)) (by rw [queryTag_wots]; decide)]
    rfl
  have hA : ∀ n, (List.range' 0 n).map (fun i => h (wireHMsg (rAt (r0 m) i) m)) = ((List.range' 0 n).map ((placesOf D hD v r0).pm m)).map g := fun n => by
    rw [List.map_map, List.map_congr_left fun c _ => hg _ (hD (mem_hmsg (rAt (r0 m) c) m)) (by rw [queryTag_wireHMsg]; decide)]; rfl
  have hG : GoodU (decodeHMsgTarget (l3CarryOf v)) (leafWord h v) = (placesOf D hD v r0).GoodD g := funext fun u => propext
    (exists_congr fun gd => and_congr Iff.rfl (forall_congr' fun l => not_congr (hW _)))
  rw [eval_signIdeal_run ha sk m hst, eval_signPlain ha sk m hst, hr] at hb
  have link := run_link (W := leafWord h v) (decodeHMsgTarget (l3CarryOf v)) (fun i => h (wireHMsg (rAt (r0 m) i) m)) M_FTS 0 0 [] [] ∅ (Nat.zero_le _)
    ⟨fun _ hp => absurd hp List.not_mem_nil, fun _ hp => absurd hp List.not_mem_nil, fun _ hp => absurd hp (Finset.notMem_empty _),
      fun _ hp => absurd hp (Finset.notMem_empty _)⟩
  have hn := plain_none (decodeHMsgTarget (l3CarryOf v)) (fun i => h (wireHMsg (rAt (r0 m) i) m)) (leafWord h v) M_FTS 0
  rw [hA M_FTS, hG] at link hn
  rcases link with e | ⟨β, h1, h2, h3, h4⟩
  · refine .inr (hn ?_)
    rcases hb with hb | hb
    · rw [show signRun (trialDigest h v (r0 m) m) (leafWord h v) M_FTS 0 0 [] [] = _ from e] at hb
      exact Option.map_eq_none_iff.1 hb
    · exact absurd (congrArg _ e) hb
  · exact .inl ⟨β, h1, h2, fun w hw => (hW w).1 (h3 w hw), h4⟩

end

/-- **The caps on a uniform table.** -/
theorem caps_le (D : Finset Query) (hD : Qhi ⊆ D) (sk : SecretKey) :
    pr (fun g : D → BitVec 256 => ∃ m, evalWithAnswerFn (extend D ∅ g) (signIdeal sk m) = none ∨
      evalWithAnswerFn (extend D ∅ g) (signIdeal sk m) ≠ evalWithAnswerFn (extend D ∅ g) (signPlain sk m)) ≤ (2 ^ 146)⁻¹ := by
  refine pr_le_ov (fun x : D => ¬ queryTag x.1 < 3) _ _ fun g0 => ?_
  have hlo : ∀ (g : D → BitVec 256) q, queryTag q < 3 → extend D ∅ (ov (fun x : D => ¬ queryTag x.1 < 3) g g0) q = extend D ∅ g0 q := fun g q hq => by
    unfold extend
    by_cases h : q ∈ D
    · rw [dif_pos h, dif_pos h, ov_neg (T := fun x : D => ¬ queryTag x.1 < 3) (not_not.2 hq)]
    · rw [dif_neg h, dif_neg h]
  have hhi : ∀ (g : D → BitVec 256) q (hq : q ∈ D), ¬ queryTag q < 3 → extend D ∅ (ov (fun x : D => ¬ queryTag x.1 < 3) g g0) q = g ⟨q, hq⟩ :=
    fun g q hq ht => by unfold extend; rw [dif_pos hq, ov_pos (T := fun x : D => ¬ queryTag x.1 < 3) ht]; rfl
  refine (pr_mono fun g ⟨m, hm⟩ => ⟨m, ?_⟩).trans
    (table_le (placesOf D hD (honestVals (extend D ∅ g0) (skSeedOf sk)) (saltOf (extend D ∅ g0) sk)))
  exact bad_of D hD sk _ _ (siteAgrees_of (circuitOf_agrees _ _ _) (hlo g)) (starts_of (starts_honestVals _ _) (hlo g))
    (fun m => by unfold saltOf; rw [hlo g _ (by rw [queryTag_wirePrfMsg]; decide)]) (hhi g) m hm

theorem pr_tableDraw (D : Finset Query) (P : (D → BitVec 256) → Prop) : Pr[P | tableDraw D] = pr P := by
  let _ : SampleableType (D → BitVec 256) := tableSampler D
  exact probEvent_uniformSample _ P

/-- **Every message gets a signature**, for every key, except with chance `2^-128`. `p` says whether all messages are signed. -/
theorem sign_fail_le_proof (sk : SecretKey) (p : OracleComp HashSpec Bool)
    (hp : ∀ h : Hash, evalWithAnswerFn h p = true ↔ ∀ msg : Message, (evalWithAnswerFn h (signIdeal sk msg)).isSome = true) :
    Pr[= false | withRandomOracle p] ≤ ((2 : ENNReal) ^ 128)⁻¹ := by
  rw [← probEvent_eq_eq_probOutput, probEvent_eager p _ (footprint p ∪ Qhi) Finset.subset_union_left, pr_tableDraw]
  refine (pr_mono fun g hg => ?_).trans ((caps_le _ Finset.subset_union_right sk).trans
    (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by decide))))
  by_contra hn
  have h1 := (hp (extend (footprint p ∪ Qhi) ∅ g)).2 fun m => by
    rw [Option.isSome_iff_ne_none]; exact fun e => hn ⟨m, .inl e⟩
  rw [hg] at h1; cases h1

end ShrincsGolfCandidate.S2795.BudF

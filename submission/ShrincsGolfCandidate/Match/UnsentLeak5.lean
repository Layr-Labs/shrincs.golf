import ShrincsGolfCandidate.Match.Unsent0Law
import ShrincsGolfCandidate.S2795.RedProjGen

/-! Draw all folded leaf answers jointly before the memo. The three
absorbing ends are unchanged. Conditioning on the actual leaf outputs
would in general change the failure probability. -/
namespace ShrincsGolfCandidate.S2769.Red.Leak

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (decodeBy_spec)
open ShrincsGolfCandidate.S2795.Budgets (RCache roRun footprint footprint_head_mem footprint_tail_sub
  tableDraw extend hashEager absorb extend_update)
open ShrincsGolfCandidate.S2795.Security.Proj (HashAbsorbs absorbs_unique absorbs_tableDraw swap2)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open scoped ENNReal

abbrev LeafDraw := Site → BitVec 256

def refresh (v : CircuitVals) (g : LeafDraw) : CircuitVals :=
  {v with av := fun s => match s with
    | .htLeaf .. => g s
    | _ => v.av s}

theorem refresh_chain (v : CircuitVals) (g : LeafDraw) (l tree lf ci) :
    ∀ st hs, labelNode (refresh v g) (chainLabel l tree lf ci st hs) =
      labelNode v (chainLabel l tree lf ci st hs)
  | 0, _ => rfl
  | _+1, _ => rfl

theorem refresh_parents (v : CircuitVals) (g : LeafDraw) (l tree lf n) :
    (parents (.htLeaf l tree lf n)).map (labelNode (refresh v g)) =
      (parents (.htLeaf l tree lf n)).map (labelNode v) := by
  refine List.map_congr_left ?_
  intro u hu
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
  exact refresh_chain _ _ _ _ _ _ _ _

theorem refresh_ctx (v : CircuitVals) (g : LeafDraw) (t : STree) :
    ctxOf (refresh v g) t = ctxOf v t := by
  cases t with
  | ht l tree => simp only [ctxOf, leafVals, refresh_parents]
  | fts p => rfl

noncomputable def slot (v : CircuitVals) (q : Query) : Option Site :=
  match frame q with
  | some (s@(.htLeaf ..), xs) =>
    if xs = (parents s).map (labelNode v) then some s else none
  | _ => none

theorem slot_key {v : CircuitVals} {q : Query} {s : Site} (h : slot v q = some s) :
    canonicalQuery v s = q := by
  unfold slot at h
  split at h
  · rename_i l tree lf n xs he
    split at h
    · rename_i e
      cases h
      rw [canonicalQuery, ← e]
      exact (decodeBy_spec he).2
    · cases h
  · cases h

theorem slot_eq (v : CircuitVals) (g : LeafDraw) (q : Query) :
    fixedLeaf (refresh v g) q = (slot v q).map g := by
  unfold fixedLeaf slot
  cases frame q with
  | none => rfl
  | some z =>
    obtain ⟨s,xs⟩ := z
    cases s <;> try rfl
    simp only [refresh_parents]
    split <;> rfl

variable [Fintype Site]

/-- Every guessed physical address either has one reserved answer, with
no alias to any other address, or a fresh entry in the remaining table. -/
noncomputable def mixed (v : CircuitVals) (D : Finset Query) : ProbComp Hash := do
  let g ← $ᵗ LeafDraw
  let z ← tableDraw D
  pure (extend D (fixedLeaf (refresh v g)) z)

omit [Fintype Site] in
theorem at_slot (v : CircuitVals) (D : Finset Query) (g : LeafDraw) (z : D → BitVec 256)
    {q : Query} {s : Site} (hs : slot v q = some s) (a : BitVec 256) :
    Function.update (extend D (fixedLeaf (refresh v g)) z) q a =
      extend D (fixedLeaf (refresh v (Function.update g s a))) z := by
  funext r
  by_cases e : r = q
  · subst r
    simp [extend, slot_eq, hs]
  rw [Function.update_of_ne e]
  simp only [extend, slot_eq]
  cases hr : slot v r with
  | none => rfl
  | some t =>
    have hn : t ≠ s := by
      rintro rfl
      exact e ((slot_key hr).symm.trans (slot_key hs))
    rw [Option.map_some, Option.map_some, Function.update_of_ne hn]

omit [Fintype Site] in
theorem off_slot (v : CircuitVals) (D : Finset Query) (g : LeafDraw) (z : D → BitVec 256)
    {q : Query} (hq : q ∈ D) (hs : slot v q = none) (a : BitVec 256) :
    Function.update (extend D (fixedLeaf (refresh v g)) z) q a =
      extend D (fixedLeaf (refresh v g)) (Function.update z ⟨q,hq⟩ a) := by
  have he : fixedLeaf (refresh v g) q = none := by rw [slot_eq, hs]; rfl
  rw [← extend_update D _ z q hq he a]
  funext r
  by_cases e : r = q
  · subst r; simp [extend]
  · rw [Function.update_of_ne e]
    unfold extend
    rw [PkI.cache_ne _ _ e]

attribute [local irreducible] footprint
theorem mixed_absorbs (v : CircuitVals) (D : Finset Query) : HashAbsorbs D (mixed v D) := by
  intro q hq γ k
  unfold mixed
  simp only [bind_assoc, pure_bind]
  cases hs : slot v q with
  | some s =>
    simp only [at_slot v D _ _ hs]
    exact absorb s fun g => tableDraw D >>= fun z => k (extend D (fixedLeaf (refresh v g)) z)
  | none =>
    simp only [off_slot v D _ _ hq hs]
    rw [swap2]
    refine evalSPMF_bind_congr' _ fun g => ?_
    let _ : SampleableType (D → BitVec 256) := S2795.Budgets.tableSampler D
    exact absorb (⟨q,hq⟩ : D) fun z => k (extend D (fixedLeaf (refresh v g)) z)

omit [Fintype Site] in
theorem eval_eq {α : Type} (p : OracleComp HashSpec α) (h h' : Hash)
    (e : ∀ q ∈ footprint p, h q = h' q) : evalWithAnswerFn h p = evalWithAnswerFn h' p := by
  induction p using OracleComp.inductionOn with
  | pure => rfl
  | query_bind q k ih =>
    change evalWithAnswerFn h (k (h q)) = evalWithAnswerFn h' (k (h' q))
    rw [e q (footprint_head_mem q k)]
    exact ih _ fun r hr => e _ (footprint_tail_sub q k _ hr)

theorem joint_law {α : Type} (v : CircuitVals) (p : OracleComp HashSpec α) :
    𝒮[(simulateQ HashSpec.randomOracle p).run' ∅] =
    𝒮[do let g ← $ᵗ LeafDraw
         (simulateQ HashSpec.randomOracle p).run' (fixedLeaf (refresh v g))] := by
  let D := footprint p
  let F : Hash → ProbComp α := fun h => pure (evalWithAnswerFn h p)
  have he := absorbs_unique (absorbs_tableDraw D) (mixed_absorbs v D) F
    (fun h h' e => by rw [show F h = F h' by unfold F; rw [eval_eq p h h' e]])
  simp only [mixed, F, bind_assoc, pure_bind] at he
  rw [hashEager p D (Finset.Subset.refl _) ∅, he]
  exact evalSPMF_bind_congr' _ fun g => (hashEager p D (Finset.Subset.refl _) _).symm

omit [Fintype Site] in
theorem run'_law {α : Type} (p : OracleComp HashSpec α) (c : RCache) (h : Memo.Room p c 0) :
    𝒮[(simulateQ HashSpec.randomOracle p).run' c] =
    𝒮[do let f ← $ᵗ (TimeN → BitVec 256)
         pure (Memo.run c (stream f) p []).out] := by
  rw [StateT.run'_eq, map_eq_bind_pure_comp, evalSPMF_bind]
  change (𝒮[roRun p c] >>= _) = _
  rw [Memo.law p c h, ← evalSPMF_bind]
  simp only [bind_assoc, Function.comp_apply, pure_bind]

/-- Joint law of the leaf bank and the remaining physical reads. -/
theorem pairU_law (v : CircuitVals) (w : WotsLeaf) (ok : List Nat → Bool) :
    𝒮[(simulateQ HashSpec.randomOracle (realU ok v w 0)).run' ∅] =
    𝒮[do let g ← $ᵗ LeafDraw
         let f ← $ᵗ (TimeN → BitVec 256)
         pure (pairU ok (refresh v g) (stream f) w)] := by
  rw [joint_law v]
  refine evalSPMF_bind_congr' _ fun g => ?_
  have h : Memo.Room (realU ok v w 0) (fixedLeaf (refresh v g)) 0 := by
    intro H _
    rw [zero_add]
    refine (Signer.fullU_calls H _ _ (Memo.weight w.sub)
      (Bud.one_up (Memo.one v w.sub) _ _ _ _) (Memo.weigh H v w.sub) _ _).trans (Memo.room w.sub)
  rw [run'_law _ _ h]
  simp only [pairU, runU, realU, refresh_ctx]

theorem pairU_event (v : CircuitVals) (w : WotsLeaf) (ok : List Nat → Bool)
    (E : Option (VT × VT) → Prop) :
    Pr[E | do let g ← $ᵗ LeafDraw
              let f ← $ᵗ (TimeN → BitVec 256)
              pure (pairU ok (refresh v g) (stream f) w)] =
    Pr[fun x => E x.1 | roRun (realU ok v w 0) ∅] := by
  have he : Pr[E | (simulateQ HashSpec.randomOracle (realU ok v w 0)).run' ∅] =
      Pr[fun x => E x.1 | roRun (realU ok v w 0) ∅] := by
    rw [StateT.run'_eq, probEvent_map]; rfl
  exact (probEvent_congr' (fun _ _ => Iff.rfl) (pairU_law v w ok).symm).trans he

/-- The outstanding list estimate is needed only with an empty cache. -/
def ListLaw (v : CircuitVals) (w : WotsLeaf) : Prop :=
  CapU.OfferLaw w.l.val 0 (ctxU w (ctxOf v w.sub)) w.sub.shape w.sub.height ∅

omit [Fintype Site] in
theorem law_bound (v : CircuitVals) (w : WotsLeaf) (h : ListLaw v w) :
    Pr[fun x => x.1 = none | roRun (realU (skipOK w.l.val) v w 0) ∅] ≤ CapU.pF w.l.val := by
  unfold ListLaw at h
  unfold realU
  generalize he : ctxU w (ctxOf v w.sub) = c at h ⊢
  have hc : 0 < htCarryT w.l.val := by unfold htCarryT; split <;> decide
  unfold WotsLeaf.sub at h ⊢
  split_ifs at h ⊢ with h0
  · have h4 : 4 ≤ posULog w.below := Nat.le_add_right _ _
    have h7 : posULog w.below < 7 := Nat.lt_succ_of_le (posULog_le _)
    simp only [STree.shape, STree.height] at h ⊢
    rw [h0] at hc h ⊢
    exact CapU.unsent_fts_le h4 h7 hc h
  · have hl := w.l.isLt
    have e : w.l.val = w.l.val - 1 + 1 := by omega
    simp only [STree.shape, STree.height] at h ⊢
    generalize w.l.val - 1 = i at e h ⊢
    rw [e] at hc h ⊢
    exact CapU.unsent_le (by omega) hc h

/-- Average over the preplanted leaf outputs as well as the stream.
The guard inputs and the three absorbing chain ends may remain fixed. -/
theorem unsent_le_all (v : CircuitVals) (w : WotsLeaf) (h : ListLaw v w) :
    Pr[fun x => x = none | do
      let g ← $ᵗ LeafDraw
      let f ← $ᵗ (TimeN → BitVec 256)
      pure (pairU (skipOK w.l.val) (refresh v g) (stream f) w)] ≤ CapU.pF w.l.val := by
  rw [pairU_event]
  exact law_bound v w h

end ShrincsGolfCandidate.S2769.Red.Leak

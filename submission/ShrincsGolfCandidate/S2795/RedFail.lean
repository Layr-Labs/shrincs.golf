import ShrincsGolfCandidate.S2795.BudFLeaf
import ShrincsGolfCandidate.S2795.RedOverLaw
import ShrincsGolfCandidate.S2795.RedSignPlant
import ShrincsGolfCandidate.S2795.Security

/-!
# The law of the failed leaves (`RedFail.lean`)

`failsOf raw`: leaves whose counter search finds no word on the counter table `raw`. `failLaw_raw`: on a uniform table, leaves fail at most as
often as independent leaves with probability `pLeaf`. `failLaw_planted` is the same for the planted game of `real_le_planted`, and
`mem_failsOf_planted` says that these are the leaves at which the real signer fails.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.BudF ShrincsGolfCandidate.S2795.Transfer ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2795.Security (FailLaw alive leafOf pLeaf ofQ)
open scoped BigOperators ENNReal

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeLeaf

/-- A search without result misses. -/
theorem miss_of_searchV {β : Type} {dec : BitVec 256 → Option β} {ok : β → Bool} {f : Nat → BitVec 256} : ∀ {fuel ctr k},
    searchV dec ok f fuel ctr k = none → Miss dec ok k ((List.range' ctr fuel).map f)
  | 0, _, _, _ => .inl fun u hu => by cases hu
  | fuel + 1, ctr, k, h => by
    unfold searchV at h
    rw [List.range'_succ, List.map_cons]
    rcases hd : dec (f ctr) with _ | v
    · rw [hd] at h
      have hg : ¬ Good dec ok (f ctr) := fun ⟨v, e, _⟩ => by rw [hd] at e; cases e
      have hs : ¬ Skip dec ok (f ctr) := fun ⟨v, e, _⟩ => by rw [hd] at e; cases e
      rcases miss_of_searchV h with a | a
      · exact .inl (List.forall_mem_cons.2 ⟨hg, a⟩)
      · refine .inr ?_
        rcases k with _ | k
        · exact .inr ⟨hg, hs, a⟩
        · exact .inr ⟨hg, hs, a⟩
    · rw [hd] at h
      dsimp only at h
      split_ifs at h with hv
      have hs : Skip dec ok (f ctr) := ⟨v, hd, hv⟩
      rcases k with _ | k
      · exact .inr (.inl hs)
      · rcases miss_of_searchV h with a | a
        · exact .inl (List.forall_mem_cons.2 ⟨fun hg => good_not_skip hg hs, a⟩)
        · exact .inr (.inl ⟨hs, a⟩)

/-- Leaf `w` finds no word on the counter table. -/
def LeafFail (raw : CtrTab) (w : WotsLeaf) : Prop := searchRaw w.l.val (fun c => raw w (ctrN c)) = none
/-- Failed leaves, with the addresses of `Security.leafOf`. -/
def failsOf (raw : CtrTab) : Set (Fin 4 × Nat) := {x | ∃ w, key w = x ∧ LeafFail raw w}

theorem mem_failsOf {raw : CtrTab} {w : WotsLeaf} : key w ∈ failsOf raw ↔ LeafFail raw w :=
  ⟨fun ⟨_, e, f⟩ => key_inj e ▸ f, fun f => ⟨_, rfl, f⟩⟩

/-- **A position is alive if its four leaves find a word.** -/
theorem mem_alive {raw : CtrTab} {p : HTPos} : p ∈ alive (failsOf raw) ↔ ∀ l, (searchRaw l.val fun c => raw (wotsLeafAt l p) (ctrN c)).isSome := by
  unfold alive
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  refine forall_congr' fun l => ?_
  rw [show leafOf l p = key (wotsLeafAt l p) from (key_at l p).symm, mem_failsOf, ← Option.ne_none_iff_isSome]; rfl

/-- **The real signer fails exactly at these leaves.** -/
theorem mem_failsOf_planted (sk : SecretKey) (pa : PrfTab) (av mv : SiteTab) (pm : MsgTab) (raw : CtrTab) (base : Hash) (w : WotsLeaf) :
    key w ∈ failsOf raw ↔ leafWord (planted sk (tabOf pa av mv pm raw) base) (tabOf pa av mv pm raw).vals w = none := by
  rw [leafWord_planted, mem_failsOf]; rfl

/-! ### Independence -/

/-- Places of the search of leaf `w`. -/
def ctrPlaces (w : WotsLeaf) : List (WotsLeaf × CtrN) := (List.range' 0 (htMaxCtr w.l.val)).map fun c => (w, ctrN c)

theorem ctrPlaces_nodup (w : WotsLeaf) : (ctrPlaces w).Nodup := by
  refine List.Nodup.map_on (fun x hx y hy h => ?_) List.nodup_range'
  rw [List.mem_range'_1] at hx hy
  have hm : htMaxCtr w.l.val < 2 ^ 24 := by unfold htMaxCtr; split <;> decide
  have e : x % 2 ^ 24 = y % 2 ^ 24 := congrArg Fin.val (Prod.ext_iff.1 h).2
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e

theorem ctrPlaces_leaf {w : WotsLeaf} {x : WotsLeaf × CtrN} (h : x ∈ ctrPlaces w) : x.1 = w := by
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 h; rfl

/-- `LeafFail` on the table with one index. -/
def MissAt (g : WotsLeaf × CtrN → BitVec 256) (w : WotsLeaf) : Prop := Miss (dec0 w.l.val) (skipOK w.l.val) SKIP_K ((ctrPlaces w).map g)

theorem missAt_of_fail {raw : CtrTab} {w : WotsLeaf} (h : LeafFail raw w) : MissAt (fun x => raw x.1 x.2) w := by
  unfold MissAt ctrPlaces; rw [List.map_map]; exact miss_of_searchV h

theorem missAt_le (F : Finset WotsLeaf) : pr (fun g => ∀ w ∈ F, MissAt g w) ≤ ∏ w ∈ F, pF w.l.val := by
  induction F using Finset.induction_on with
  | empty => exact (pr_le_one _).trans_eq Finset.prod_empty.symm
  | insert w F hw ih =>
    rw [Finset.prod_insert hw, mul_comm]
    refine (pr_mono (Q := fun g => (∀ w' ∈ F, MissAt g w') ∧ MissAt g w) fun g hg =>
      ⟨fun w' h' => hg w' (Finset.mem_insert_of_mem h'), hg w (Finset.mem_insert_self _ _)⟩).trans
      ((pr_and_le (fun x => x ∈ ctrPlaces w) _ _ (pF w.l.val) (fun g g0 => ?_) fun g0 _ => ?_).trans (mul_le_mul' ih le_rfl))
    · refine forall₂_congr fun w' h' => ?_
      have hn : ∀ x ∈ ctrPlaces w', ¬ x ∈ ctrPlaces w := fun x hx hx' => by
        have e : w = w' := (ctrPlaces_leaf hx').symm.trans (ctrPlaces_leaf hx)
        rw [e] at hw; exact hw h'
      unfold MissAt
      rw [List.map_congr_left fun x hx => ov_neg (T := fun x => x ∈ ctrPlaces w) (hn x hx)]
    · refine (pr_mono fun g hg => ?_).trans (miss_le w.l.isLt ((by decide : ∀ l < 4, 0 < htCarryT l) _ w.l.isLt) (ctrPlaces w) (ctrPlaces_nodup w)
        (by rw [ctrPlaces, List.length_map, List.length_range']))
      unfold MissAt at hg
      rwa [List.map_congr_left fun x hx => ov_pos (T := fun x => x ∈ ctrPlaces w) hx] at hg

/-- A uniform table with two indices as a table with one. -/
theorem prob_uncurry {A B V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype V] [SampleableType (A → B → V)]
    (P : (A → B → V) → Prop) : Pr[P | $ᵗ (A → B → V)] = pr fun g : A × B → V => P fun a b => g (a, b) := by
  have e := pr_equiv (Equiv.curry A B V) P
  refine Eq.trans ?_ e.symm
  rw [Gen.prob_uniform, pr, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem leafFail_le (F : Finset WotsLeaf) : Pr[fun raw => ∀ w ∈ F, LeafFail raw w | ($ᵗ CtrTab : ProbComp CtrTab)] ≤ ∏ w ∈ F, pF w.l.val := by
  rw [prob_uncurry]
  exact (pr_mono fun g hg w hw => missAt_of_fail (hg w hw)).trans (missAt_le F)

/-- **Lemma 13.** Leaves fail independently, with the probability of the sheet. -/
theorem failLaw_raw : FailLaw ($ᵗ CtrTab) failsOf := fun F => by
  by_cases hF : ∀ x ∈ F, ∃ w, key w = x
  · have e : F = (Finset.univ.filter fun w => key w ∈ F).image key := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => by obtain ⟨w, rfl⟩ := hF x hx; exact ⟨w, hx, rfl⟩, fun ⟨w, hw, e⟩ => e ▸ hw⟩
    refine le_trans (probEvent_mono'' (q := fun raw => ∀ w ∈ Finset.univ.filter fun w => key w ∈ F, LeafFail raw w)
      fun raw hg w hw => mem_failsOf.1 (hg (key w) (Finset.mem_filter.1 hw).2))
      ((leafFail_le (Finset.univ.filter fun w => key w ∈ F)).trans (le_of_eq ?_))
    conv_rhs => rw [e]
    rw [Finset.prod_image fun x _ y _ h => key_inj h]
    exact Finset.prod_congr rfl fun w _ => congrArg ENNReal.ofReal (Tail.pR_eq w.l.val).symm
  · refine le_trans (le_of_eq (probEvent_eq_zero fun raw _ hg => hF fun x hx => ?_)) bot_le
    obtain ⟨w, e, -⟩ := hg x hx; exact ⟨w, e⟩

/-! ### The planted game -/

theorem FailLaw.bind {α Env : Type} {σ : ProbComp α} {τ : α → ProbComp Env} {fails : Env → Set (Fin 4 × Nat)} (h : ∀ a, FailLaw (τ a) fails) :
    FailLaw (σ >>= τ) fails := fun F => probEvent_bind_le_of_forall_le fun a _ => h a F

/-- Later draws that keep the failed leaves. -/
theorem FailLaw.next {α Env : Type} {σ : ProbComp α} {τ : α → ProbComp Env} {f : α → Set (Fin 4 × Nat)} {fails : Env → Set (Fin 4 × Nat)}
    (h : FailLaw σ f) (hf : ∀ a, ∀ e ∈ support (τ a), fails e = f a) : FailLaw (σ >>= τ) fails := fun F =>
  (probEvent_bind_le_probEvent fun a _ hn => probEvent_eq_zero fun e he hg => hn fun x hx => hf a e he ▸ hg x hx).trans (h F)

/-- All draws of `real_le_planted` before the run. -/
structure PlantEnv (D : Finset Query) where
  w : Plant
  pa : PrfTab
  pm : MsgTab
  raw : CtrTab
  g : D → BitVec 256

noncomputable def plantEnv (D : Finset Query) : ProbComp (PlantEnv D) := do
  let w ← $ᵗ Plant
  let pa ← prfGiven w
  let pm ← $ᵗ MsgTab
  let raw ← $ᵗ CtrTab
  let g ← tableDraw D
  return ⟨w, pa, pm, raw, g⟩

/-- **Lemma 13 for the planted key.** -/
theorem failLaw_planted (D : Finset Query) : FailLaw (plantEnv D) fun e => failsOf e.raw :=
  FailLaw.bind fun _ => FailLaw.bind fun _ => FailLaw.bind fun _ => FailLaw.next failLaw_raw fun raw e he => by
    rw [support_bind] at he
    obtain ⟨g, -, he⟩ := Set.mem_iUnion₂.1 he
    rw [support_pure] at he
    rw [Set.mem_singleton_iff.1 he]

end ShrincsGolfCandidate.S2795.Red

-- Modified 2026-12-18 by Kasimir. Paired HT0 and two-book signer completeness.
-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.UnsentCap
import ShrincsGolfCandidate.Match.UnsentPlantEval
set_option debug.skipKernelTC true

/-! All-message sampling. A first draw supplies the original table and
the unused part of the oracle. Exchange the private search cells and
digest trials with independent coordinates from one uniform inner draw.
Trial addresses depend only on message PRF cells, which stay fixed. -/

namespace ShrincsGolfCandidate.S2769.Red.SignU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wirePrfMsg)

variable {P : Pairs} {h : Hash} {seed : BitVec 128}
variable {α : Type} [Fintype α] [DecidableEq α] {L : CapU.Places α} {g : α → BitVec 256}

attribute [local irreducible] PairedVerify.NewRow.signTreeM PairedVerify.tryFts signTopM PairedVerify.NewRow.openLayer in
set_option maxHeartbeats 600000 in
theorem Searches.tracks (S : Searches P h seed) (t : Top) (ht : P topTree = some t.pair)
    (miss : ∀ w : WotsLeaf, P w.sub = none → L.Fail g w) :
    L.Tracks g h seed t (Valid P) := by
  intro r gd c c' hc _ e
  have lost (l : Nat) (hl : l < 3) (he : P (here gd.pos ⟨l, by omega⟩) = none) :
      L.Fail g (wotsLeafAt ⟨l+1, by omega⟩ gd.pos) := by
    apply miss; rw [sub_succ gd.pos hl]; exact he
  have last (he : P (.fts (posFin gd.pos)) = none) : L.Fail g (wotsLeafAt 0 gd.pos) := by
    apply miss; rw [sub_zero]; exact he
  unfold PairedVerify.NewRow.signAttemptM at e
  dsimp only at e
  split at e
  · rename_i hf
    rw [evalWithAnswerFn_pure] at e
    obtain rfl := Sum.inl.inj e
    rcases Bool.or_eq_true_iff.1 hf with hf | hf
    · exact ⟨hc, 1, lost 0 (by decide) (hc.low _ (List.contains_iff_mem.1 hf)), rfl, rfl⟩
    · exact ⟨hc, 0, last (hc.last _ (List.contains_iff_mem.1 hf)), rfl, rfl⟩
  have h3 : P (here gd.pos 3) = some t.pair := (congrArg P (top_tree gd.pos)).trans ht
  have h2 := S.step hc gd.pos (l := 2) (by decide) (q := t.pair) h3
  rw [evalWithAnswerFn_bind] at e
  rcases e2 : evalWithAnswerFn h (PairedVerify.NewRow.signTreeM seed gd.pos 2 (sibling gd.pos 3 t.pair) c) with _ | ⟨w2,a2,c2⟩ <;>
    rw [e2] at h2 e
  · rw [evalWithAnswerFn_pure] at e
    obtain rfl := Sum.inl.inj e
    exact ⟨⟨hc.win, hc.low, hc.last⟩, 3, lost 2 (by decide) h2, rfl, rfl⟩
  obtain ⟨hp2,hc2,u2,d2⟩ := h2
  have h1 := S.step hc2 gd.pos (l := 1) (by decide) (q := w2.pair) hp2
  dsimp only at e
  rw [evalWithAnswerFn_bind] at e
  rcases e1 : evalWithAnswerFn h (PairedVerify.NewRow.signTreeM seed gd.pos 1 (sibling gd.pos 2 w2.pair) c2) with _ | ⟨w1,a1,c1⟩ <;>
    rw [e1] at h1 e
  · rw [evalWithAnswerFn_pure] at e
    obtain rfl := Sum.inl.inj e
    exact ⟨⟨hc2.win, hc2.low, hc2.last⟩, 2, lost 1 (by decide) h1, u2, congrArg (List.cons _) d2⟩
  obtain ⟨hp1,hc1,u1,d1⟩ := h1
  have h0 := S.step hc1 gd.pos (l := 0) (by decide) (q := w1.pair) hp1
  dsimp only at e
  rw [evalWithAnswerFn_bind] at e
  rcases e0 : evalWithAnswerFn h (PairedVerify.NewRow.signTreeM seed gd.pos 0 (sibling gd.pos 1 w1.pair) c1) with _ | ⟨w0,a0,c0⟩ <;>
    rw [e0] at h0 e
  · rw [evalWithAnswerFn_pure] at e
    obtain rfl := Sum.inl.inj e
    exact ⟨hc1.mark1 h0, 1, lost 0 (by decide) h0, u1.trans u2, d1.trans d2⟩
  obtain ⟨hp0,hc0,u0,d0⟩ := h0
  dsimp only at e
  rw [evalWithAnswerFn_bind] at e
  rcases ef : evalWithAnswerFn h (PairedVerify.tryFts seed gd (sibling gd.pos 0 w0.pair)) with _ | ⟨f,ds⟩ <;>
    rw [ef] at e
  · rw [evalWithAnswerFn_pure] at e
    obtain rfl := Sum.inl.inj e
    have hf := S.fts gd _ hp0 ef
    exact ⟨hc0.mark0 hf, 0, last hf, u0.trans (u1.trans u2), d0.trans (d1.trans d2)⟩
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e
  cases e



def target (P : Pairs) (i : Nat) :=
  (PairedVerify.NewRow.authTopStrip (topSib ⟨(P topTree).getD default, []⟩ i)).2

theorem target_lt (P : Pairs) (i : Nat) : target P i < WIRE_T :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (show 0 < WIRE_T by decide)) (by decide)

def Digests (sk : SecretKey) (h : Hash) (b : CapU.Hi → BitVec 256) : Prop :=
  ∀ m i, i < M_FTS →
    h (wireHMsg (widen (saltAt (saltSeed (h (wirePrfMsg (skPrfOf sk) m))) i)) m) =
      b (.inr (m, Fin.ofNat _ i))

attribute [local instance] CapU.fintypeLeaf

/-- The selected top pair determines the digest target. Sparse opening
state does not affect it. This uses a single hash for every message. -/
theorem Searches.path [Fintype Site] {sk : SecretKey} (S : Searches P h (skSeedOf sk))
    {v : CircuitVals} {b : CapU.Hi → BitVec 256} (laws : CapU.ListLaws)
    (ht : (evalWithAnswerFn h (htTreeM (skSeedOf sk) 3 0)).top = P topTree)
    (good : (P topTree).isSome)
    (miss : ∀ w : WotsLeaf, P w.sub = none → CapU.failH v b w)
    (hd : Digests sk h b) :
    (CapU.placesOf v (target P) (target_lt P) laws).Path b h sk := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 good
  unfold CapU.Places.Path
  rw [Corr.eval_sparse_tree]
  refine ⟨q, ht.trans hq, ?_, ⟨Valid P, init P, S.tracks _ hq miss⟩, hd⟩
  change _ = target P
  unfold target
  rw [hq]
  rfl

end ShrincsGolfCandidate.S2769.Red.SignU

namespace ShrincsGolfCandidate.S2769.Red.Bank

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wirePrfMsg wireHMsg_inj)
open ShrincsGolfCandidate.S2795.Red (decodeBy decodeBy_spec decodeBy_eq)
open ShrincsGolfCandidate.S2795.Budgets (footprint extend tableDraw tableSampler hashEager)
open ShrincsGolfCandidate.S2795.BudF (pr pr_equiv pr_congr pr_prod)
open scoped ENNReal

noncomputable section

abbrev Raw := BitVec 256
abbrev Trial := Message × Fin (2^26)
abbrev Index (D : Finset Query) := HKey ⊕ ↥D
abbrev Outer (D : Finset Query) := Index D → Raw

def trial (t : HTab) (i : Trial) : Query :=
  wireHMsg (widen (saltAt (saltSeed (t (.msg i.1))) i.2.val)) i.1

theorem trial_inj (t : HTab) : Function.Injective (trial t) := by
  rintro ⟨m,i⟩ ⟨m',j⟩ e
  obtain ⟨hr,hm⟩ := wireHMsg_inj e
  change m = m' at hm
  subst m'
  have he := widen_inj hr
  have hh : i.val = j.val := CapU.saltAt_inj (t (.msg m)) i.isLt j.isLt he
  rw [Fin.ext hh]

def pm (t : HTab) := decodeBy (fun _ => True) (trial t)
theorem pm_trial (t : HTab) (i : Trial) : pm t (trial t i) = some i :=
  decodeBy_eq (P := fun _ => True) (f := trial t) (a := i) (fun _ _ _ _ h => trial_inj t h) trivial

variable {D : Finset Query}

def table (x : Outer D) : HTab := fun k => x (.inl k)
def rest (x : Outer D) : Hash := extend D ∅ (fun q => x (.inr q))

def cell (x : Outer D) : Index D → Option CapU.Hi
  | .inl k => (route k).map Sum.inl
  | .inr q => (pm (table x) q.val).map Sum.inr

theorem cell_inj (x : Outer D) (i j : Index D) (z : CapU.Hi)
    (hi : cell x i = some z) (hj : cell x j = some z) : i = j := by
  cases i <;> cases j <;> simp only [cell, Option.map_eq_some_iff] at hi hj <;>
    obtain ⟨a,ha,rfl⟩ := hi <;> obtain ⟨b,hb,e⟩ := hj <;> cases e
  · exact congrArg Sum.inl ((back_route ha).symm.trans (back_route hb))
  · exact congrArg Sum.inr (Subtype.ext ((decodeBy_spec ha).2.symm.trans (decodeBy_spec hb).2))

def take (x : Outer D) (b : Draw) : Outer D := fun i =>
  match cell x i with
  | some z => b z
  | none => x i

theorem take_table (x : Outer D) (b : Draw) :
    table (take x b) = fill (table x) b := by
  funext k
  unfold table take fill
  simp only [cell]
  cases route k <;> rfl

theorem cell_take (x : Outer D) (b : Draw) : cell (take x b) = cell x := by
  have he : trial (table (take x b)) = trial (table x) := rfl
  funext i
  cases i with
  | inl => rfl
  | inr q => simp only [cell, pm, he]

open Classical in
def give (x : Outer D) (b : Draw) : Draw := fun z =>
  if h : ∃ i, cell x i = some z then x h.choose else b z

theorem give_some {x : Outer D} (b : Draw) {i : Index D} {z : CapU.Hi}
    (hi : cell x i = some z) : give x b z = x i := by
  have he : ∃ j, cell x j = some z := ⟨i,hi⟩
  rw [give, dif_pos he, cell_inj x _ _ _ he.choose_spec hi]

theorem take_twice (x : Outer D) (b : Draw) : take (take x b) (give x b) = x := by
  funext i
  rw [take, cell_take, take]
  cases hi : cell x i with
  | none => rfl
  | some z => exact give_some b hi

theorem give_twice (x : Outer D) (b : Draw) : give (take x b) (give x b) = b := by
  funext z
  by_cases he : ∃ i, cell x i = some z
  · obtain ⟨i,hi⟩ := he
    rw [give_some _ (show cell (take x b) i = some z by rw [cell_take, hi]), take, hi]
  · have hn : ¬∃ i, cell (take x b) i = some z := by rw [cell_take]; exact he
    rw [give, dif_neg hn, give, dif_neg he]

def swap (D : Finset Query) : Outer D × Draw ≃ Outer D × Draw where
  toFun y := (take y.1 y.2, give y.1 y.2)
  invFun y := (take y.1 y.2, give y.1 y.2)
  left_inv _ := Prod.ext (take_twice _ _) (give_twice _ _)
  right_inv _ := Prod.ext (take_twice _ _) (give_twice _ _)


def scope (sk : SecretKey) : Finset Query :=
  (footprint (CapU.allSigns sk) ∪ footprint (htTreeM (skSeedOf sk) 3 0)) ∪
    (Finset.univ : Finset (MRVal × Message)).image fun u => wireHMsg (widen u.1) u.2

theorem mem_scope (sk : SecretKey) (t : HTab) (i : Trial) : trial t i ∈ scope sk := by
  simp only [scope, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨(saltAt (saltSeed (t (.msg i.1))) i.2.val, i.1), rfl⟩

def oracle (sk : SecretKey) (x : Outer D) := planted sk (table x) (rest x)

theorem digests (sk : SecretKey) (x : Outer (scope sk)) (b : Draw) :
    SignU.Digests sk (oracle sk (take x b)) b := by
  intro m i hi
  rw [oracle, PlantU.msg, PlantU.hMsg]
  let j : Trial := (m, ⟨i, hi.trans (by decide)⟩)
  have he : Fin.ofNat (2^26) i = j.2 := Fin.ext (Nat.mod_eq_of_lt j.2.isLt)
  rw [he]
  change rest (take x b) (trial (table x) j) = b (.inr j)
  have hq := mem_scope sk (table x) j
  simp only [rest, extend, hq, dif_pos, take, cell, pm_trial, Option.map]
  rfl

attribute [local instance] CapU.fintypeLeaf PkACD.finite_hKey
local instance : Fintype HKey := Fintype.ofFinite _
local instance : DecidableEq HKey := Classical.decEq _

theorem sample_pair {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    [SampleableType A] [SampleableType B] (P : A × B → Prop) :
    pr P = expectedValue ($ᵗ A) (fun a => Pr[fun b => P (a,b) | $ᵗ B]) := by
  rw [pr_prod, S2795.Red.Gen.ev_uniform, mul_comm, ← div_eq_mul_inv]
  simp only [CapU.pr_unif]

theorem ordinary {α : Type} (sk : SecretKey) (p : OracleComp HashSpec α) (hD : footprint p ⊆ D)
    (B : α → Prop) :
    Pr[B | withRandomOracle p] =
      pr (fun x : Outer D => B (evalWithAnswerFn (oracle sk x) p)) := by
  classical
  let _ : SampleableType (D → Raw) := tableSampler D
  let e := Equiv.sumArrowEquivProdArrow HKey (↥D) Raw
  let F : HTab × (↥D → Raw) → Prop := fun y =>
    B (evalWithAnswerFn (planted sk y.1 (extend D ∅ y.2)) p)
  have he : pr (fun x : Outer D => B (evalWithAnswerFn (oracle sk x) p)) = pr F := pr_equiv e F
  rw [he, sample_pair, withRandomOracle, ← probEvent_evalSPMF, hashEager p D hD, probEvent_evalSPMF]
  let G := fun z : ↥D → Raw => Pr[B | (pure (evalWithAnswerFn (extend D ∅ z) p) : ProbComp α)]
  rw [probEvent_bind_eq_expectedValue]
  change expectedValue (tableDraw D) G = _
  rw [← PkACD.table_planted (plan sk) D G]
  congr 1
  funext t
  change _ = Pr[B ∘ (fun z => evalWithAnswerFn (planted sk t (extend D ∅ z)) p) | tableDraw D]
  rw [← probEvent_map (tableDraw D) (fun z => evalWithAnswerFn (planted sk t (extend D ∅ z)) p) B,
    map_eq_bind_pure_comp, probEvent_bind_eq_expectedValue]
  congr 1
  funext z
  have ee := Leak.eval_eq p
    (extend D ∅ (fun q : ↥D => planted sk t (extend D ∅ z) q.val))
    (planted sk t (extend D ∅ z)) (fun q hq => S2795.Red.extend_self _ _ (hD hq))
  unfold G
  change Pr[B | (pure (evalWithAnswerFn
    (extend D ∅ (fun q : ↥D => planted sk t (extend D ∅ z) q.val)) p) : ProbComp α)] = _
  rw [ee]
  rfl


variable [Fintype Site]

theorem mixed (sk : SecretKey) (B : Bool → Prop) :
    Pr[B | withRandomOracle (CapU.allSigns sk)] =
      pr (fun y : Outer (scope sk) × Draw =>
        B (evalWithAnswerFn (oracle sk (take y.1 y.2)) (CapU.allSigns sk))) := by
  let D := scope sk
  have hd : footprint (CapU.allSigns sk) ⊆ D :=
    fun _ h => Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl h)))
  rw [ordinary sk _ hd]
  let F : Outer D → Prop := fun x => B (evalWithAnswerFn (oracle sk x) (CapU.allSigns sk))
  exact ((pr_equiv (swap D) (fun y => F y.1)).trans
    (CapU.pr_part (Equiv.refl (Outer D × Draw)) F)).symm

def pairs (x : Outer D) := SignU.selected (table x).vals (table x).sr

omit [Fintype Site] in
theorem top_eq (x : Outer D) (b : Draw) : pairs (take x b) topTree = pairs x topTree := by
  unfold pairs
  rw [take_table]
  exact top _ _

omit [Fintype Site] in
theorem failed (x : Outer D) (b : Draw) (w : WotsLeaf)
    (e : pairs (take x b) w.sub = none) : CapU.failH (table x).vals b w := by
  unfold pairs SignU.selected at e
  rw [take_table, leaf] at e
  exact e

omit [Fintype Site] in
theorem target_eq (x : Outer D) (b : Draw) :
    SignU.target (pairs (take x b)) = SignU.target (pairs x) := by
  unfold SignU.target
  rw [top_eq]

variable {sk : SecretKey}
    (inputs : ∀ t base, PlantU.Inputs sk t base)
include inputs

omit [Fintype Site] in
theorem top_law :
    pr (fun x : Outer (scope sk) => ¬(pairs x topTree).isSome) =
    Pr[fun r => r.top = none | withRandomOracle (htTreeM (skSeedOf sk) 3 0)] := by
  have hd : footprint (htTreeM (skSeedOf sk) 3 0) ⊆ scope sk :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  rw [ordinary sk _ hd]
  apply pr_congr
  intro x
  rw [oracle, (inputs (table x) (rest x)).top]
  change ¬(pairs x topTree).isSome ↔ pairs x topTree = none
  cases pairs x topTree <;> simp

theorem path (laws : CapU.ListLaws) (x : Outer (scope sk)) (b : Draw)
    (good : (pairs x topTree).isSome) :
    (CapU.placesOf (table x).vals (SignU.target (pairs x)) (SignU.target_lt _) laws).Path
      b (oracle sk (take x b)) sk := by
  have I := inputs (table (take x b)) (rest (take x b))
  have hg : (pairs (take x b) topTree).isSome := by rw [top_eq]; exact good
  have hp := I.replay.searches.path laws I.top hg (failed x b) (digests sk x b)
  change (CapU.placesOf (table x).vals (SignU.target (pairs (take x b))) (SignU.target_lt _) laws).Path
      b (oracle sk (take x b)) sk at hp
  have ht := target_eq x b
  simp only [ht] at hp
  exact hp

def projection (laws : CapU.ListLaws) (I : ∀ t base, PlantU.Inputs sk t base) :
    CapU.Projection sk laws (Outer (scope sk)) where
  oracle x b := oracle sk (take x b)
  values x := (table x).vals
  target x := SignU.target (pairs x)
  lt x := SignU.target_lt (pairs x)
  good x := (pairs x topTree).isSome
  top := top_law I
  law := mixed sk
  path := path I laws

omit inputs in
theorem simulates_of (laws : CapU.ListLaws) (I : ∀ k t base, PlantU.Inputs k t base) :
    CapU.Simulates laws :=
  fun k => ⟨Outer (scope k), inferInstance, ⟨projection laws (I k)⟩⟩

end
end ShrincsGolfCandidate.S2769.Red.Bank

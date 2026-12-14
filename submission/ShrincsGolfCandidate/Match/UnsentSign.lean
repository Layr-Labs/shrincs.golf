import ShrincsGolfCandidate.Match.UnsentPlantEval

/-! All-message sampling. A first draw supplies the original table and
the unused part of the oracle. Exchange the private search cells and
digest trials with independent coordinates from one uniform inner draw.
Trial addresses depend only on message PRF cells, which stay fixed. -/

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
  wireHMsg (widen (rAtM (rOfAnsM (t (.msg i.1))) i.2.val)) i.1

theorem trial_inj (t : HTab) : Function.Injective (trial t) := by
  rintro ⟨m,i⟩ ⟨m',j⟩ e
  obtain ⟨hr,hm⟩ := wireHMsg_inj e
  change m = m' at hm
  subst m'
  have he := widen_inj hr
  unfold rAtM at he
  have hh := congrArg BitVec.toNat (add_left_cancel he)
  have hl : 2^26 < 2 ^ SALT_BITS := by decide
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (i.isLt.trans hl),
    Nat.mod_eq_of_lt (j.isLt.trans hl)] at hh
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
  exact Or.inr ⟨(rAtM (rOfAnsM (t (.msg i.1))) i.2.val, i.1), rfl⟩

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

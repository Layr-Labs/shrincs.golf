/-
K3 kill test (cover certificate), the reduction ("Lemma 1" of notes/HGT.md, for every x).

`coverCount P x` (pairs: list of `x` codewords, derivable target) is rewritten as a sum over the hidden/revealed
patterns of the `k` groups; each pattern contributes a product of per-group factors (inclusion-exclusion sums
`domAlt` over the chain-tuple table of one revealed group) times one factor for the hidden groups
(`domAlt` over the table of group-chain distance tuples).  Everything that remains is a finite computation on
those two tables.
-/
import ShrincsGolfCandidate.BigRung.Cover.Defs
import ShrincsGolfCandidate.BigRung.Cover.Count

namespace ShrincsGolfCandidate.BigRung.Cover

open Finset Polynomial
open scoped Classical

variable {P : Params} {x : ℕ}

/-! ### Skeletons -/

/-- Skeleton of what a codeword says about a group: `none` if revealed, the group-chain distance if hidden. -/
def sk : GroupWord P → Option (Fin P.w2)
  | .inl _ => none
  | .inr b => some b

/-- Group-chain distance in a skeleton entry (`0` for a revealed group). -/
def odist {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some b => b

theorem hdist_eq (y : GroupWord P) : y.hdist = odist (sk y) := by cases y <;> rfl

theorem isRight_eq (y : GroupWord P) : y.isRight = (sk y).isSome := by cases y <;> rfl

theorem isLeft_iff (y : GroupWord P) : y.isLeft = true ↔ sk y = none := by cases y <;> simp [sk]

theorem sk_eq_some_iff (y : GroupWord P) (b : Fin P.w2) : sk y = some b ↔ y = .inr b := by
  cases y <;> simp [sk]

theorem sk_eq_none_iff (y : GroupWord P) : sk y = none ↔ ∃ a, y = .inl a := by
  cases y <;> simp [sk]

/-- A skeleton row is valid: `j` hidden groups, group-chain distances summing to `d_h`. -/
def ValidSk (P : Params) (r : Fin P.k → Option (Fin P.w2)) : Prop :=
  #{g | (r g).isSome} = P.j ∧ ∑ g, odist (r g) = P.dh

theorem isCodeword_iff (c : Fin P.k → GroupWord P) :
    IsCodeword P c ↔ ValidSk P (fun g => sk (c g)) := by
  unfold IsCodeword ValidSk
  simp only [hdist_eq, isRight_eq]

/-! ### From codewords to raw matrices -/

/-- Raw pairs (list of `x` rows, target row) of group words that are codewords and satisfy the derivability
predicate group by group. -/
noncomputable def rawSet (P : Params) (x : ℕ) :
    Finset ((Fin x → Fin P.k → GroupWord P) × (Fin P.k → GroupWord P)) :=
  {q | ((∀ t, IsCodeword P (q.1 t)) ∧ IsCodeword P q.2) ∧ ∀ g, GroupDer (fun t => q.1 t g) (q.2 g)}

theorem coverCount_eq_card_rawSet (P : Params) (x : ℕ) : coverCount P x = #(rawSet P x) := by
  unfold coverCount rawSet
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun p => ⟨(fun t => (p.1.1 t).1, p.1.2.1),
        ⟨⟨fun t => (p.1.1 t).2, p.1.2.2⟩, (derivable_iff _ _).1 p.2⟩⟩
      invFun := fun q => ⟨(fun t => ⟨q.1.1 t, q.2.1.1 t⟩, ⟨q.1.2, q.2.1.2⟩), (derivable_iff _ _).2 q.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }

/-! ### Fibres of the skeleton map -/

/-- Group words with a given skeleton entry. -/
noncomputable def fibS (o : Option (Fin P.w2)) : Finset (GroupWord P) := {y | sk y = o}

/-- Group columns (list of `x` group words, target group word) with a given skeleton that satisfy the
derivability predicate of one group. -/
noncomputable def colSet (P : Params) (x : ℕ) (p : (Fin x → Option (Fin P.w2)) × Option (Fin P.w2)) :
    Finset ((Fin x → GroupWord P) × GroupWord P) :=
  {col ∈ Fintype.piFinset (fun t => fibS (p.1 t)) ×ˢ fibS p.2 | GroupDer col.1 col.2}

/-- Number of group columns with a given skeleton that satisfy the derivability predicate. -/
noncomputable def omega (P : Params) (x : ℕ) (p : (Fin x → Option (Fin P.w2)) × Option (Fin P.w2)) : ℕ :=
  #(colSet P x p)

theorem mem_colSet {p : (Fin x → Option (Fin P.w2)) × Option (Fin P.w2)}
    {col : (Fin x → GroupWord P) × GroupWord P} :
    col ∈ colSet P x p ↔ ((∀ t, sk (col.1 t) = p.1 t) ∧ sk col.2 = p.2) ∧ GroupDer col.1 col.2 := by
  simp [colSet, fibS, Fintype.mem_piFinset]

/-- Valid skeleton rows. -/
noncomputable def VR (P : Params) : Finset (Fin P.k → Option (Fin P.w2)) := {r | ValidSk P r}

theorem card_rawSet (P : Params) (x : ℕ) :
    #(rawSet P x) = ∑ R ∈ Fintype.piFinset (fun _ : Fin x => VR P) ×ˢ VR P,
      ∏ g, omega P x (fun t => R.1 t g, R.2 g) := by
  let skel : (Fin x → Fin P.k → GroupWord P) × (Fin P.k → GroupWord P) →
      (Fin x → Fin P.k → Option (Fin P.w2)) × (Fin P.k → Option (Fin P.w2)) :=
    fun q => (fun t g => sk (q.1 t g), fun g => sk (q.2 g))
  have hmaps : Set.MapsTo skel ↑(rawSet P x) ↑(Fintype.piFinset (fun _ : Fin x => VR P) ×ˢ VR P) := by
    intro q hq
    have hq' : ((∀ t, IsCodeword P (q.1 t)) ∧ IsCodeword P q.2) ∧
        ∀ g, GroupDer (fun t => q.1 t g) (q.2 g) := by simpa [rawSet] using hq
    have : (∀ t, ValidSk P ((skel q).1 t)) ∧ ValidSk P (skel q).2 :=
      ⟨fun t => (isCodeword_iff _).1 (hq'.1.1 t), (isCodeword_iff _).1 hq'.1.2⟩
    simpa [VR, Fintype.mem_piFinset] using this
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun R hR => ?_
  have hR' : (∀ t, ValidSk P (R.1 t)) ∧ ValidSk P R.2 := by
    simpa [VR, Fintype.mem_piFinset] using hR
  unfold omega
  rw [← Fintype.card_piFinset]
  refine Finset.card_nbij' (fun q g => (fun t => q.1 t g, q.2 g))
    (fun M => (fun t g => (M g).1 t, fun g => (M g).2)) ?_ ?_ ?_ ?_
  · intro q hq
    have hq' : (((∀ t, IsCodeword P (q.1 t)) ∧ IsCodeword P q.2) ∧
        ∀ g, GroupDer (fun t => q.1 t g) (q.2 g)) ∧ skel q = R := by simpa [rawSet] using hq
    have h1 : ∀ t g, sk (q.1 t g) = R.1 t g := fun t g =>
      congr_fun (congr_fun (congr_arg Prod.fst hq'.2) t) g
    have h2 : ∀ g, sk (q.2 g) = R.2 g := fun g => congr_fun (congr_arg Prod.snd hq'.2) g
    simp only [Finset.mem_coe, Fintype.mem_piFinset]
    intro g
    exact mem_colSet.2 ⟨⟨fun t => h1 t g, h2 g⟩, hq'.1.2 g⟩
  · intro M hM
    have hM' : ∀ g, ((∀ t, sk ((M g).1 t) = R.1 t g) ∧ sk (M g).2 = R.2 g) ∧
        GroupDer (M g).1 (M g).2 := fun g => mem_colSet.1 (Fintype.mem_piFinset.1 hM g)
    have hs1 : ∀ t, (fun g => sk ((M g).1 t)) = R.1 t := fun t => funext fun g => (hM' g).1.1 t
    have hs2 : (fun g => sk (M g).2) = R.2 := funext fun g => (hM' g).1.2
    have hsk : skel (fun t g => (M g).1 t, fun g => (M g).2) = R :=
      Prod.ext (funext fun t => hs1 t) hs2
    have hc1 : ∀ t, IsCodeword P (fun g => (M g).1 t) := fun t => by
      rw [isCodeword_iff, hs1 t]; exact hR'.1 t
    have hc2 : IsCodeword P (fun g => (M g).2) := by
      rw [isCodeword_iff, hs2]; exact hR'.2
    have : (((∀ t, IsCodeword P (fun g => (M g).1 t)) ∧ IsCodeword P (fun g => (M g).2)) ∧
        ∀ g, GroupDer (M g).1 (M g).2) ∧ skel (fun t g => (M g).1 t, fun g => (M g).2) = R :=
      ⟨⟨⟨hc1, hc2⟩, fun g => (hM' g).2⟩, hsk⟩
    simpa [rawSet] using this
  · intro q _; rfl
  · intro M _; rfl

/-! ### Row families -/

theorem prod_ite_mem_univ {κ M : Type*} [Fintype κ] [DecidableEq κ] [CommMonoid M] (I : Finset κ)
    (A B : κ → M) : ∏ g, (if g ∈ I then A g else B g) = (∏ g ∈ I, A g) * ∏ g ∈ Iᶜ, B g := by
  rw [← Finset.prod_mul_prod_compl I]
  congr 1
  · exact Finset.prod_congr rfl fun g hg => if_pos hg
  · exact Finset.prod_congr rfl fun g hg => if_neg (Finset.mem_compl.1 hg)

/-- The `s`-tuples in `[0, w)` with sum `d` form a row family for every set `I` of coordinates. -/
theorem rowFam_tuple (s w d : ℕ) (I : Finset (Fin s)) :
    RowFam (univ : Finset {a : Fin s → Fin w // ∑ i, (a i : ℕ) = d}) (fun a i => (a.1 i : ℕ)) I
      (s - #I) w d := by
  refine ⟨fun a _ g _ => (a.1 g).2, fun S hS => ?_⟩
  let S' : Fin s → Finset ℕ := fun i => if i ∈ I then S i else range w
  have hS' : ∀ i, S' i ⊆ range w := by
    intro i
    by_cases hi : i ∈ I
    · simp only [S', if_pos hi]; exact hS i hi
    · simp only [S', if_neg hi]; exact Finset.Subset.refl _
  rw [cfilter_eq]
  refine (Finset.card_bij (t := sumSet S' d) (fun a _ i => (a.1 i : ℕ)) ?_ ?_ ?_).trans ?_
  · intro a ha
    have ha' := (Finset.mem_filter.1 ha).2
    simp only [sumSet, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, a.2⟩
    by_cases hi : i ∈ I
    · simp only [S', if_pos hi]; exact ha' i hi
    · simp only [S', if_neg hi]; exact Finset.mem_range.2 (a.1 i).2
  · intro a _ b _ hab
    apply Subtype.ext
    funext i
    exact Fin.ext (congr_fun hab i)
  · intro v hv
    simp only [sumSet, Finset.mem_filter, Fintype.mem_piFinset] at hv
    have hlt : ∀ i, v i < w := fun i => Finset.mem_range.1 (hS' i (hv.1 i))
    refine ⟨⟨fun i => ⟨v i, hlt i⟩, hv.2⟩, ?_, rfl⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun g hg => ?_⟩
    have := hv.1 g
    simp only [S', if_pos hg] at this
    exact this
  · rw [card_sumSet]
    congr 1
    have h1 : ∀ i, gf (S' i) = if i ∈ I then gf (S i) else geom w := by
      intro i
      by_cases hi : i ∈ I
      · simp only [S', if_pos hi]
      · simp only [S', if_neg hi]; rfl
    simp_rw [h1]
    rw [prod_ite_mem_univ, Finset.prod_const, Finset.card_compl, Fintype.card_fin]

theorem odist_lt_of_isSome {n : ℕ} (o : Option (Fin n)) (h : o.isSome = true) : odist o < n := by
  cases o with
  | none => simp at h
  | some b => exact b.2

theorem odist_eq_zero_of_isSome_false {n : ℕ} (o : Option (Fin n)) (h : o.isSome = false) :
    odist o = 0 := by
  cases o with
  | none => rfl
  | some b => simp at h

theorem option_ext_of_odist {n : ℕ} (o o' : Option (Fin n)) (hs : o.isSome = o'.isSome)
    (hd : odist o = odist o') : o = o' := by
  cases o <;> cases o' <;> simp_all [odist, Fin.ext_iff]

/-- Skeleton rows whose hidden groups are exactly those flagged by `f`, with group-chain distances summing
to `d_h`. -/
noncomputable def ORow (P : Params) (f : Fin P.k → Bool) : Finset (Fin P.k → Option (Fin P.w2)) :=
  {r | (∀ g, (r g).isSome = f g) ∧ ∑ g, odist (r g) = P.dh}

theorem mem_ORow {f : Fin P.k → Bool} {r : Fin P.k → Option (Fin P.w2)} :
    r ∈ ORow P f ↔ (∀ g, (r g).isSome = f g) ∧ ∑ g, odist (r g) = P.dh := by
  simp [ORow]

/-- The skeleton rows with a given set of hidden groups form a row family for every set `I` of hidden groups. -/
theorem rowFam_orow (P : Params) (f : Fin P.k → Bool) (I : Finset (Fin P.k))
    (hI : ∀ g ∈ I, f g = true) :
    RowFam (ORow P f) (fun r g => odist (r g)) I (#{g | f g = true} - #I) P.w2 P.dh := by
  have hlt : ∀ r ∈ ORow P f, ∀ g, f g = true → odist (r g) < P.w2 := by
    intro r hr g hg
    exact odist_lt_of_isSome _ (((mem_ORow.1 hr).1 g).trans hg)
  refine ⟨fun r hr g hg => hlt r hr g (hI g hg), fun S hS => ?_⟩
  let S' : Fin P.k → Finset ℕ :=
    fun g => if g ∈ I then S g else if f g = true then range P.w2 else {0}
  have hS' : ∀ g, f g = true → S' g ⊆ range P.w2 := by
    intro g hf
    by_cases hg : g ∈ I
    · simp only [S', if_pos hg]; exact hS g hg
    · simp only [S', if_neg hg, if_pos hf]; exact Finset.Subset.refl _
  rw [cfilter_eq]
  refine (Finset.card_bij (t := sumSet S' P.dh) (fun r _ g => odist (r g)) ?_ ?_ ?_).trans ?_
  · intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_filter.1 hr
    have hr' := mem_ORow.1 hr1
    simp only [sumSet, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun g => ?_, hr'.2⟩
    by_cases hg : g ∈ I
    · simp only [S', if_pos hg]; exact hr2 g hg
    · by_cases hf : f g = true
      · simp only [S', if_neg hg, if_pos hf]; exact Finset.mem_range.2 (hlt r hr1 g hf)
      · simp only [S', if_neg hg, if_neg hf]
        have hf' : f g = false := by simpa using hf
        rw [odist_eq_zero_of_isSome_false _ ((hr'.1 g).trans hf')]
        exact Finset.mem_singleton_self 0
  · intro r hr r' hr' h
    have h1 := (mem_ORow.1 (Finset.mem_filter.1 hr).1).1
    have h2 := (mem_ORow.1 (Finset.mem_filter.1 hr').1).1
    funext g
    exact option_ext_of_odist _ _ ((h1 g).trans (h2 g).symm) (congr_fun h g)
  · intro v hv
    simp only [sumSet, Finset.mem_filter, Fintype.mem_piFinset] at hv
    have hlt' : ∀ g, f g = true → v g < P.w2 := fun g hf => Finset.mem_range.1 (hS' g hf (hv.1 g))
    have hzero : ∀ g, f g = false → v g = 0 := by
      intro g hf
      have hg : g ∉ I := fun hg => by simpa [hf] using hI g hg
      have := hv.1 g
      simp only [S', if_neg hg, hf] at this
      simpa using this
    let r : Fin P.k → Option (Fin P.w2) :=
      fun g => if hf : f g = true then some ⟨v g, hlt' g hf⟩ else none
    have hrs : ∀ g, (r g).isSome = f g := by
      intro g
      by_cases hf : f g = true
      · simp only [r, dif_pos hf]; exact hf.symm
      · simp only [r, dif_neg hf]; simpa using hf
    have hrd : ∀ g, odist (r g) = v g := by
      intro g
      by_cases hf : f g = true
      · simp only [r, dif_pos hf]; rfl
      · simp only [r, dif_neg hf]
        exact (hzero g (by simpa using hf)).symm
    refine ⟨r, ?_, funext hrd⟩
    refine Finset.mem_filter.2 ⟨mem_ORow.2 ⟨hrs, ?_⟩, fun g hg => ?_⟩
    · rw [← hv.2]; exact Finset.sum_congr rfl fun g _ => hrd g
    · show odist (r g) ∈ S g
      rw [hrd g]
      have := hv.1 g
      simp only [S', if_pos hg] at this
      exact this
  · rw [card_sumSet]
    congr 1
    have h1 : ∀ g, gf (S' g) = if g ∈ I then gf (S g) else if f g = true then geom P.w2 else 1 := by
      intro g
      by_cases hg : g ∈ I
      · simp only [S', if_pos hg]
      · by_cases hf : f g = true
        · simp only [S', if_neg hg, if_pos hf]; rfl
        · simp only [S', if_neg hg, if_neg hf]
          rw [gf_singleton, pow_zero]
    simp_rw [h1]
    rw [prod_ite_mem_univ, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have h2 : (Iᶜ.filter fun g => f g = true) = (univ.filter fun g => f g = true) \ I := by
      ext g; simp [and_comm]
    have h3 : I ⊆ univ.filter fun g => f g = true := fun g hg =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hI g hg⟩
    rw [h2, Finset.card_sdiff_of_subset h3]

/-! ### The weight of a column skeleton -/

/-- Number of signatures that reveal the group in a column skeleton. -/
def nrevO (q : Fin x → Option (Fin P.w2)) : ℕ := #{t | q t = none}

theorem mem_fibS {o : Option (Fin P.w2)} {y : GroupWord P} : y ∈ fibS o ↔ sk y = o := by
  simp [fibS]

theorem fibS_none_eq : (fibS none : Finset (GroupWord P)) = univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext y
  rw [mem_fibS, Finset.mem_map]
  cases y with
  | inl a => simp [sk]
  | inr b => simp [sk]

theorem fibS_some_eq (b : Fin P.w2) : (fibS (some b) : Finset (GroupWord P)) = {Sum.inr b} := by
  ext y
  rw [mem_fibS, Finset.mem_singleton]
  cases y with
  | inl a => simp [sk]
  | inr b' => simp [sk]

theorem prod_card_fibS (q : Fin x → Option (Fin P.w2)) :
    ∏ t, #(fibS (q t) : Finset (GroupWord P)) = Fintype.card (ChainTuple P) ^ nrevO q := by
  have h : ∀ t, #(fibS (q t) : Finset (GroupWord P))
      = if q t = none then Fintype.card (ChainTuple P) else 1 := by
    intro t
    cases hq : q t with
    | none => rw [fibS_none_eq, Finset.card_map, Finset.card_univ]; simp
    | some b => rw [fibS_some_eq, Finset.card_singleton]; simp
  simp_rw [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

theorem pos_nrevO_iff (q : Fin x → Option (Fin P.w2)) : 0 < nrevO q ↔ ∃ t, q t = none := by
  unfold nrevO
  rw [Finset.card_pos]
  constructor
  · rintro ⟨t, ht⟩
    rw [Finset.mem_filter] at ht
    exact ⟨t, ht.2⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ht⟩

theorem mem_colProd (q : Fin x → Option (Fin P.w2)) (o : Option (Fin P.w2))
    {col : (Fin x → GroupWord P) × GroupWord P} :
    col ∈ Fintype.piFinset (fun t => fibS (q t)) ×ˢ fibS o ↔
      (∀ t, sk (col.1 t) = q t) ∧ sk col.2 = o := by
  simp [fibS, Fintype.mem_piFinset]

/-- Target hidden: the column is fine iff the group was revealed at least once or some hidden distance is at least
the target's; the chain tuples of the revealing signatures are free. -/
theorem omega_some (q : Fin x → Option (Fin P.w2)) (b' : Fin P.w2) :
    omega P x (q, some b')
      = (if 0 < nrevO q ∨ ∃ t b, q t = some b ∧ (b' : ℕ) ≤ (b : ℕ) then 1 else 0)
        * Fintype.card (ChainTuple P) ^ nrevO q := by
  unfold omega colSet
  have hG : ∀ col ∈ Fintype.piFinset (fun t => fibS (q t)) ×ˢ (fibS (some b') : Finset (GroupWord P)),
      (GroupDer col.1 col.2 ↔ (0 < nrevO q ∨ ∃ t b, q t = some b ∧ (b' : ℕ) ≤ (b : ℕ))) := by
    intro col hcol
    have h1 : (∀ t, sk (col.1 t) = q t) ∧ sk col.2 = some b' := (mem_colProd q (some b')).1 hcol
    have h2 : col.2 = .inr b' := (sk_eq_some_iff _ _).1 h1.2
    rw [h2]
    simp only [GroupDer]
    have h3 : (∃ t, (col.1 t).isLeft = true) ↔ 0 < nrevO q := by
      rw [pos_nrevO_iff]
      constructor
      · rintro ⟨t, ht⟩; exact ⟨t, by rw [← h1.1 t]; exact (isLeft_iff _).1 ht⟩
      · rintro ⟨t, ht⟩; exact ⟨t, (isLeft_iff _).2 (by rw [h1.1 t]; exact ht)⟩
    have h4 : (∃ t b, col.1 t = .inr b ∧ (b' : ℕ) ≤ (b : ℕ)) ↔ ∃ t b, q t = some b ∧ (b' : ℕ) ≤ (b : ℕ) := by
      constructor
      · rintro ⟨t, b, hb, hle⟩
        exact ⟨t, b, by rw [← h1.1 t]; exact (sk_eq_some_iff _ _).2 hb, hle⟩
      · rintro ⟨t, b, hb, hle⟩
        exact ⟨t, b, (sk_eq_some_iff _ _).1 (by rw [h1.1 t]; exact hb), hle⟩
    rw [h3, h4]
  rw [Finset.filter_congr hG]
  by_cases hp : 0 < nrevO q ∨ ∃ t b, q t = some b ∧ (b' : ℕ) ≤ (b : ℕ)
  · rw [if_pos hp, one_mul, Finset.filter_true_of_mem (fun _ _ => hp), Finset.card_product,
      Fintype.card_piFinset, fibS_some_eq, Finset.card_singleton, mul_one]
    exact prod_card_fibS q
  · rw [if_neg hp, zero_mul, Finset.filter_false_of_mem (fun _ _ => hp), Finset.card_empty]

/-- Every signature is too small on chain `i`: the group word `y` does not reveal a distance on chain `i` that is
at least the target's. -/
def badChain (i : Fin P.s) (y y' : GroupWord P) : Prop :=
  ¬ ∃ a a', y = .inl a ∧ y' = .inl a' ∧ (a'.1 i : ℕ) ≤ (a.1 i : ℕ)

theorem card_bad_none (I : Finset (Fin P.s)) (a' : ChainTuple P) :
    #(cfilter (fun y => ∀ i ∈ I, badChain i y (.inl a')) (fibS (none : Option (Fin P.w2))))
      = ((∏ i ∈ I, geom (a'.1 i : ℕ)) * geom P.w ^ (P.s - #I)).coeff P.dg := by
  rw [← (rowFam_tuple P.s P.w P.dg I).card_lt (fun i => (a'.1 i : ℕ)) (fun i _ => (a'.1 i).2),
    fibS_none_eq]
  refine (Finset.card_bij (fun a _ => (Sum.inl a : GroupWord P)) ?_ ?_ ?_).symm
  · intro a ha
    rw [mem_cfilter] at ha ⊢
    refine ⟨Finset.mem_map.2 ⟨a, Finset.mem_univ _, rfl⟩, fun i hi => ?_⟩
    rintro ⟨a1, a2, h1, h2, hle⟩
    cases h1
    cases h2
    exact absurd (ha.2 i hi) (not_lt.2 hle)
  · intro a _ b _ h
    exact Sum.inl.inj h
  · intro y hy
    rw [mem_cfilter] at hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hy.1
    refine ⟨a, ?_, rfl⟩
    rw [mem_cfilter]
    refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
    by_contra hlt
    exact hy.2 i hi ⟨a, a', rfl, rfl, not_lt.1 hlt⟩

theorem card_bad_some (I : Finset (Fin P.s)) (b : Fin P.w2) (y' : GroupWord P) :
    #(cfilter (fun y => ∀ i ∈ I, badChain i y y') (fibS (some b) : Finset (GroupWord P))) = 1 := by
  rw [fibS_some_eq]
  have : cfilter (fun y => ∀ i ∈ I, badChain i y y') ({Sum.inr b} : Finset (GroupWord P))
      = {Sum.inr b} := by
    ext y
    rw [mem_cfilter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, fun i _ => by rintro ⟨a, a', h, -⟩; cases h⟩
  rw [this, Finset.card_singleton]

/-- Inclusion-exclusion sum of the canonical nested sums over all subsets of a finite set. -/
theorem sum_powerset_Acanon {ι : Type*} (Z : Finset ι) (n w d c : ℕ) :
    ∑ I ∈ Z.powerset, (-1 : ℤ) ^ #I * (Acanon n w d #I c : ℤ) = domAlt n w d #Z c := by
  rw [Finset.sum_powerset_apply_card (f := fun m => (-1 : ℤ) ^ m * (Acanon n w d m c : ℤ))]
  unfold domAlt
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [nsmul_eq_mul]
  ring

/-- Target revealed: inclusion-exclusion over the chains on which every revealing signature is too small. -/
theorem omega_none (q : Fin x → Option (Fin P.w2)) :
    (omega P x (q, none) : ℤ) = if nrevO q = 0 then 0 else domAlt P.s P.w P.dg P.s (nrevO q) := by
  unfold omega colSet
  by_cases h0 : nrevO q = 0
  · rw [if_pos h0]
    have hno : ∀ col ∈ Fintype.piFinset (fun t => fibS (q t)) ×ˢ (fibS none : Finset (GroupWord P)),
        ¬ GroupDer col.1 col.2 := by
      intro col hcol hG
      have h1 : (∀ t, sk (col.1 t) = q t) ∧ sk col.2 = none := (mem_colProd q none).1 hcol
      obtain ⟨a', ha'⟩ := (sk_eq_none_iff _).1 h1.2
      rw [ha'] at hG
      obtain ⟨⟨t, ht⟩, -⟩ := hG
      have hpos : 0 < nrevO q := (pos_nrevO_iff q).2 ⟨t, by rw [← h1.1 t]; exact (isLeft_iff _).1 ht⟩
      omega
    rw [Finset.filter_false_of_mem hno]
    simp
  · rw [if_neg h0]
    obtain ⟨t0, ht0⟩ := (pos_nrevO_iff q).1 (Nat.pos_of_ne_zero h0)
    have hG : ∀ col ∈ Fintype.piFinset (fun t => fibS (q t)) ×ˢ (fibS none : Finset (GroupWord P)),
        (GroupDer col.1 col.2 ↔ ∀ i ∈ (univ : Finset (Fin P.s)), ∃ t, ¬ badChain i (col.1 t) col.2) := by
      intro col hcol
      have h1 : (∀ t, sk (col.1 t) = q t) ∧ sk col.2 = none := (mem_colProd q none).1 hcol
      obtain ⟨a', ha'⟩ := (sk_eq_none_iff _).1 h1.2
      rw [ha']
      simp only [GroupDer, badChain, not_not, Finset.mem_univ, true_implies]
      constructor
      · rintro ⟨-, h⟩ i
        obtain ⟨t, a, hta, hle⟩ := h i
        exact ⟨t, a, a', hta, rfl, hle⟩
      · intro h
        refine ⟨⟨t0, (isLeft_iff _).2 (by rw [h1.1 t0]; exact ht0)⟩, fun i => ?_⟩
        obtain ⟨t, a, a'', hta, ha'', hle⟩ := h i
        have : a'' = a' := (Sum.inl.inj ha'').symm
        exact ⟨t, a, hta, this ▸ hle⟩
    have hset : Finset.filter (fun col : (Fin x → GroupWord P) × GroupWord P => GroupDer col.1 col.2)
          (Fintype.piFinset (fun t => fibS (q t)) ×ˢ (fibS none : Finset (GroupWord P)))
        = cfilter (fun p => ∀ i ∈ (univ : Finset (Fin P.s)), ∃ t, ¬ badChain i (p.1 t) p.2)
          (Fintype.piFinset (fun t => fibS (q t)) ×ˢ (fibS none : Finset (GroupWord P))) := by
      ext col
      rw [Finset.mem_filter, mem_cfilter]
      exact ⟨fun ⟨h, hg⟩ => ⟨h, (hG col h).1 hg⟩, fun ⟨h, hg⟩ => ⟨h, (hG col h).2 hg⟩⟩
    rw [hset, card_dom_eq]
    have hinner : ∀ I : Finset (Fin P.s), ∀ a' : ChainTuple P,
        ∏ t, ((#(cfilter (fun y => ∀ i ∈ I, badChain i y (.inl a')) (fibS (q t))) : ℕ) : ℤ)
          = (((((∏ i ∈ I, geom (a'.1 i : ℕ)) * geom P.w ^ (P.s - #I)).coeff P.dg) ^ nrevO q : ℕ) : ℤ) := by
      intro I a'
      have h : ∀ t, #(cfilter (fun y => ∀ i ∈ I, badChain i y (.inl a')) (fibS (q t)))
          = if q t = none then ((∏ i ∈ I, geom (a'.1 i : ℕ)) * geom P.w ^ (P.s - #I)).coeff P.dg
            else 1 := by
        intro t
        cases hq : q t with
        | none => rw [card_bad_none]; simp
        | some b => rw [card_bad_some]; simp
      rw [← Nat.cast_prod]
      congr 1
      simp_rw [h]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rfl
    have hsum : ∀ I : Finset (Fin P.s),
        ∑ y' ∈ (fibS none : Finset (GroupWord P)),
          ∏ t, ((#(cfilter (fun y => ∀ i ∈ I, badChain i y y') (fibS (q t))) : ℕ) : ℤ)
        = (Acanon P.s P.w P.dg #I (nrevO q) : ℤ) := by
      intro I
      rw [fibS_none_eq, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      simp_rw [hinner I]
      rw [← Nat.cast_sum]
      congr 1
      exact sum_rowFam (rowFam_tuple P.s P.w P.dg I) (nrevO q)
    simp_rw [hsum]
    rw [sum_powerset_Acanon, Finset.card_univ, Fintype.card_fin]

/-! ### Patterns: which signatures hide which group -/

/-- Hidden/revealed pattern of one group: a flag (`true` = hidden) for each of the `x` signatures, and one for the
target. -/
abbrev Pat (x : ℕ) : Type := (Fin x → Bool) × Bool

/-- Number of signatures that reveal the group (`c_g` in notes/HGT.md). -/
def Pat.nrev (p : Pat x) : ℕ := #{t | p.1 t = false}

/-- The group is hidden in every signature and in the target. -/
def Pat.allHid (p : Pat x) : Prop := p.2 = true ∧ ∀ t, p.1 t = true

instance (p : Pat x) : Decidable p.allHid :=
  inferInstanceAs (Decidable (p.2 = true ∧ ∀ t, p.1 t = true))

/-- Per-group factor of a pattern.  Target hidden: the chain tuples of the revealing signatures are free
(`n_g ^ c_g`).  Target revealed: `0` if the group was never revealed, otherwise the number of
(`c_g` chain tuples, target chain tuple) with the target dominated by the componentwise maximum, as an
inclusion-exclusion sum. -/
noncomputable def wtZ (P : Params) (p : Pat x) : ℤ :=
  if p.2 = true then (Fintype.card (ChainTuple P) : ℤ) ^ p.nrev
  else if p.nrev = 0 then 0 else domAlt P.s P.w P.dg P.s p.nrev

/-- Every signature and the target hide exactly `j` groups. -/
def colsOK (P : Params) (F : Fin P.k → Pat x) : Prop :=
  (∀ t, #{g | (F g).1 t = true} = P.j) ∧ #{g | (F g).2 = true} = P.j

/-- Pattern matrix of a pair of skeletons. -/
def shapeF (R : (Fin x → Fin P.k → Option (Fin P.w2)) × (Fin P.k → Option (Fin P.w2))) :
    Fin P.k → Pat x :=
  fun g => (fun t => (R.1 t g).isSome, (R.2 g).isSome)

theorem eq_none_of_isSome_false {α : Type*} (o : Option α) (h : o.isSome = false) : o = none := by
  cases o <;> simp_all

theorem exists_of_isSome {α : Type*} (o : Option α) (h : o.isSome = true) : ∃ b, o = some b := by
  cases o with
  | none => simp at h
  | some b => exact ⟨b, rfl⟩

theorem mem_VRprod {R : (Fin x → Fin P.k → Option (Fin P.w2)) × (Fin P.k → Option (Fin P.w2))} :
    R ∈ Fintype.piFinset (fun _ : Fin x => VR P) ×ˢ VR P ↔ (∀ t, ValidSk P (R.1 t)) ∧ ValidSk P R.2 := by
  simp [VR, Fintype.mem_piFinset]

theorem mem_ORowprod (F : Fin P.k → Pat x)
    {R : (Fin x → Fin P.k → Option (Fin P.w2)) × (Fin P.k → Option (Fin P.w2))} :
    R ∈ Fintype.piFinset (fun t => ORow P (fun g => (F g).1 t)) ×ˢ ORow P (fun g => (F g).2) ↔
      (∀ t, (∀ g, (R.1 t g).isSome = (F g).1 t) ∧ ∑ g, odist (R.1 t g) = P.dh) ∧
        (∀ g, (R.2 g).isSome = (F g).2) ∧ ∑ g, odist (R.2 g) = P.dh := by
  simp [Fintype.mem_piFinset, mem_ORow]

theorem fibre_shape (F : Fin P.k → Pat x) (hF : colsOK P F) :
    {R ∈ Fintype.piFinset (fun _ : Fin x => VR P) ×ˢ VR P | shapeF R = F}
      = Fintype.piFinset (fun t => ORow P (fun g => (F g).1 t)) ×ˢ ORow P (fun g => (F g).2) := by
  ext R
  rw [Finset.mem_filter, mem_VRprod, mem_ORowprod]
  constructor
  · rintro ⟨⟨hv1, hv2⟩, hs⟩
    have h1 : ∀ t g, (R.1 t g).isSome = (F g).1 t := fun t g =>
      congr_fun (congr_arg Prod.fst (congr_fun hs g)) t
    have h2 : ∀ g, (R.2 g).isSome = (F g).2 := fun g => congr_arg Prod.snd (congr_fun hs g)
    exact ⟨fun t => ⟨fun g => h1 t g, (hv1 t).2⟩, h2, hv2.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun t => ⟨?_, (h1 t).2⟩, ⟨?_, h3⟩⟩, ?_⟩
    · rw [← hF.1 t]
      congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(h1 t).1 g]
    · rw [← hF.2]
      congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h2 g]
    · funext g
      exact Prod.ext (funext fun t => (h1 t).1 g) (h2 g)

theorem colsOK_of_shape {R : (Fin x → Fin P.k → Option (Fin P.w2)) × (Fin P.k → Option (Fin P.w2))}
    (hR : R ∈ Fintype.piFinset (fun _ : Fin x => VR P) ×ˢ VR P) : colsOK P (shapeF R) := by
  rw [mem_VRprod] at hR
  exact ⟨fun t => (hR.1 t).1, hR.2.1⟩

/-- Groups hidden in every signature and in the target. -/
noncomputable def Zs (F : Fin P.k → Pat x) : Finset (Fin P.k) := {g | (F g).allHid}

theorem mem_Zs {F : Fin P.k → Pat x} {g : Fin P.k} : g ∈ Zs F ↔ (F g).2 = true ∧ ∀ t, (F g).1 t = true := by
  unfold Zs
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem prod_omega_fibre (F : Fin P.k → Pat x)
    (R : (Fin x → Fin P.k → Option (Fin P.w2)) × (Fin P.k → Option (Fin P.w2)))
    (hR : R ∈ Fintype.piFinset (fun t => ORow P (fun g => (F g).1 t)) ×ˢ ORow P (fun g => (F g).2)) :
    ∏ g, (omega P x (fun t => R.1 t g, R.2 g) : ℤ)
      = (∏ g, wtZ P (F g))
        * (if ∀ g ∈ Zs F, ∃ t, ¬ (odist (R.1 t g) < odist (R.2 g)) then 1 else 0) := by
  rw [mem_ORowprod] at hR
  obtain ⟨h1, h2, -⟩ := hR
  have key : ∀ g, (omega P x (fun t => R.1 t g, R.2 g) : ℤ)
      = wtZ P (F g) * (if g ∈ Zs F then
          (if ∃ t, ¬ (odist (R.1 t g) < odist (R.2 g)) then (1 : ℤ) else 0) else 1) := by
    intro g
    have hn : nrevO (fun t => R.1 t g) = (F g).nrev := by
      unfold nrevO Pat.nrev
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← (h1 t).1 g]
      cases R.1 t g <;> simp
    by_cases hg2 : (F g).2 = true
    · -- target hidden
      obtain ⟨b', hb'⟩ := exists_of_isSome _ ((h2 g).trans hg2)
      rw [hb', omega_some, hn]
      unfold wtZ
      rw [if_pos hg2]
      by_cases hgZ : g ∈ Zs F
      · rw [if_pos hgZ]
        have hall := (mem_Zs.1 hgZ).2
        have hn0 : (F g).nrev = 0 := by
          unfold Pat.nrev
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t _
          rw [hall t]
          simp
        have hiff : ((0 < (F g).nrev ∨ ∃ t b, R.1 t g = some b ∧ (b' : ℕ) ≤ (b : ℕ)) ↔
            ∃ t, ¬ (odist (R.1 t g) < odist (some b'))) := by
          constructor
          · rintro (h | ⟨t, b, hb, hle⟩)
            · omega
            · exact ⟨t, by rw [hb]; exact not_lt.2 hle⟩
          · rintro ⟨t, ht⟩
            obtain ⟨b, hb⟩ := exists_of_isSome _ (((h1 t).1 g).trans (hall t))
            rw [hb] at ht
            exact Or.inr ⟨t, b, hb, not_lt.1 ht⟩
        rw [if_congr hiff rfl rfl, hn0]
        push_cast
        ring
      · rw [if_neg hgZ]
        have hpos : 0 < (F g).nrev := by
          unfold Pat.nrev
          rw [Finset.card_pos]
          by_contra hne
          apply hgZ
          rw [mem_Zs]
          refine ⟨hg2, fun t => ?_⟩
          by_contra ht
          exact hne ⟨t, by simpa using ht⟩
        rw [if_pos (Or.inl hpos)]
        push_cast
        ring
    · -- target revealed
      have hg2' : (F g).2 = false := by simpa using hg2
      have hnone : R.2 g = none := eq_none_of_isSome_false _ ((h2 g).trans hg2')
      have hgZ : g ∉ Zs F := fun h => hg2 (mem_Zs.1 h).1
      rw [hnone, omega_none, hn, if_neg hgZ, mul_one]
      unfold wtZ
      rw [if_neg hg2]
  simp_rw [key]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_boole]
  by_cases h : ∀ g ∈ Zs F, ∃ t, ¬ (odist (R.1 t g) < odist (R.2 g))
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-- The hidden parts: pairs (`x` skeleton rows, target skeleton row) with given hidden sets, such that on every
group hidden throughout the target's distance is at most one of the earlier distances. -/
theorem card_hidden_dom (F : Fin P.k → Pat x) (hF : colsOK P F) :
    ((#(cfilter (fun R : (Fin x → Fin P.k → Option (Fin P.w2)) × (Fin P.k → Option (Fin P.w2)) =>
          ∀ g ∈ Zs F, ∃ t, ¬ (odist (R.1 t g) < odist (R.2 g)))
        (Fintype.piFinset (fun t => ORow P (fun g => (F g).1 t)) ×ˢ ORow P (fun g => (F g).2))) : ℕ) : ℤ)
      = domAlt P.j P.w2 P.dh #(Zs F) x := by
  rw [card_dom_eq (fun t => ORow P (fun g => (F g).1 t)) (ORow P (fun g => (F g).2)) (Zs F)
    (fun g r r' => odist (r g) < odist (r' g)), ← sum_powerset_Acanon]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [Finset.mem_powerset] at hI
  have hI1 : ∀ t, ∀ g ∈ I, (F g).1 t = true := fun t g hg => (mem_Zs.1 (hI hg)).2 t
  have hI2 : ∀ g ∈ I, (F g).2 = true := fun g hg => (mem_Zs.1 (hI hg)).1
  have hX : ∀ t, RowFam (ORow P (fun g => (F g).1 t)) (fun r g => odist (r g)) I (P.j - #I) P.w2 P.dh :=
    fun t => by
      have := rowFam_orow P (fun g => (F g).1 t) I (hI1 t)
      rwa [hF.1 t] at this
  have hY : RowFam (ORow P (fun g => (F g).2)) (fun r g => odist (r g)) I (P.j - #I) P.w2 P.dh := by
    have := rowFam_orow P (fun g => (F g).2) I hI2
    rwa [hF.2] at this
  congr 1
  unfold Acanon
  rw [← sum_rowFam hY x, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r' hr' => ?_
  have hcl : ∀ t, #(cfilter (fun r => ∀ g ∈ I, odist (r g) < odist (r' g)) (ORow P (fun g => (F g).1 t)))
      = ((∏ g ∈ I, geom (odist (r' g))) * geom P.w2 ^ (P.j - #I)).coeff P.dh :=
    fun t => (hX t).card_lt (fun g => odist (r' g)) (fun g hg => hY.1 r' hr' g hg)
  simp_rw [hcl]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rfl

/-- **Lemma 1 (closed form of the cover count), for every `x`.**
The number of pairs (list of `x` codewords, derivable target codeword) is a sum over the hidden/revealed
patterns `F` of the `k` groups (every signature and the target hide exactly `j` groups) of the product of the
per-group factors `wtZ` times the factor of the hidden parts, which depends only on the number of groups hidden
throughout. -/
theorem coverCount_eq_sum_patterns (P : Params) (x : ℕ) :
    (coverCount P x : ℤ) = ∑ F : Fin P.k → Pat x,
      if colsOK P F then (∏ g, wtZ P (F g)) * domAlt P.j P.w2 P.dh #{g | (F g).allHid} x else 0 := by
  rw [coverCount_eq_card_rawSet, card_rawSet, Nat.cast_sum]
  simp_rw [Nat.cast_prod]
  rw [← Finset.sum_fiberwise _ shapeF]
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases hF : colsOK P F
  · rw [if_pos hF, fibre_shape F hF, Finset.sum_congr rfl (prod_omega_fibre F), ← Finset.mul_sum,
      Finset.sum_boole, ← cfilter_eq, card_hidden_dom F hF]
    rfl
  · rw [if_neg hF]
    have hempty : {R ∈ Fintype.piFinset (fun _ : Fin x => VR P) ×ˢ VR P | shapeF R = F} = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro R hR hs
      exact hF (hs ▸ colsOK_of_shape hR)
    rw [hempty, Finset.sum_empty]

end ShrincsGolfCandidate.BigRung.Cover

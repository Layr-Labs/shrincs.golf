/-
Big rung, `big/SPEC.md` 5.2: `UNRANK_SUBSET` and `UNRANK_CODEWORD` for the frozen child
`(k, s, w, d_g, j, w2, d_h) = (7, 3, 32, 31, 5, 16, 25)`, into `Cover.Codeword child`.

* `unrankSubset k m r`: the combinatorial number system with SPEC's loop (for `t = m .. 1`: `c = t - 1`,
  while `C(c+1, t) ≤ r`: `c = c + 1`; then `r = r - C(c, t)`), returned in increasing order;
* `slot r_set g`: where group `g` sits in the codeword of subset rank `r_set`: the `t`-th revealed group
  (`inl t`) or the `t`-th hidden group (`inr t`), groups taken in increasing order (the reference's `ia`/`ib`
  walk);
* `unrankCodeword ρ`: `r_set = ρ mod C(k,m)`, `r_h = (ρ div C(k,m)) mod n_h`, then `r_a` of the revealed groups
  in increasing group order, each `mod n_g` (SPEC 5.2 verbatim), the hidden distances from
  `UNRANK_TUPLE(r_h, j, w2, d_h)`, the chain distances from `UNRANK_TUPLE(r_a, s, w, d_g)`;
* `unrankCodeword_bijective`: a bijection from `[0, |C|)` onto `Cover.Codeword child`. Hence a uniform rank
  gives a uniform codeword (`card_codeword`: `|Codeword child| = |C|`).

The finite facts about the 21 subsets of the frozen child are checked by `decide`; the tuple parts are the
general bijection of `Spec.Tuples`.
-/
import ShrincsGolfCandidate.BigRung.Spec.Params
import ShrincsGolfCandidate.BigRung.Spec.Tuples
import ShrincsGolfCandidate.BigRung.Spec.LayerCodec

namespace ShrincsGolfCandidate.BigRung.Spec

open Finset Cover

/-! ### `UNRANK_SUBSET` -/

/-- The inner `while` of `UNRANK_SUBSET`, fuel `n`: increase `c` while `C(c+1, t) ≤ r`. -/
def growC (t r : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | n + 1, c => if Nat.choose (c + 1) t ≤ r then growC t r n (c + 1) else c

/-- The elements `r_t, r_{t-1}, ..., r_1` (decreasing), fuel `k` for each inner loop. -/
def unrankSubsetAux (k : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | t + 1, r =>
    let c := growC (t + 1) r k t
    c :: unrankSubsetAux k t (r - Nat.choose c (t + 1))

/-- `UNRANK_SUBSET(r)`: the `m`-subset `{r_1 < ... < r_m}` of `[0, k)`, in increasing order. -/
def unrankSubset (k m r : ℕ) : List ℕ := (unrankSubsetAux k m r).reverse

/-! ### Frozen counts -/

/-- `n_g = cnt(s, w, d_g)`. -/
abbrev NG : ℕ := cnt child.s child.w child.dg
/-- `n_h = cnt(j, w2, d_h)`. -/
abbrev NH : ℕ := cnt child.j child.w2 child.dh
/-- `C(k, m)`. -/
abbrev NSETS : ℕ := Nat.choose child.k REVEALED

theorem ng_eq : NG = 528 := by
  rw [NG, cnt_eq_cntRows _ 31 _ _ (by decide) (by decide)]; decide +kernel
theorem nh_eq : NH = 20176 := by
  rw [NH, cnt_eq_cntRows _ 25 _ _ (by decide) (by decide)]; decide +kernel
theorem nsets_eq : NSETS = 21 := by decide

/-- `|C| = C(k,m) n_h n_g^2`, in the order in which `UNRANK_CODEWORD` takes the digits. -/
theorem codewords_split : CODEWORDS = NSETS * (NH * (NG * NG)) := by
  rw [ng_eq, nh_eq, nsets_eq]; decide

/-! ### Position of a group in the codeword -/

/-- Group `g` in the codeword of subset rank `r`: `(true, ia)` if it is the `ia`-th revealed group,
`(false, ib)` if it is the `ib`-th hidden group (`ia`, `ib` = revealed resp. hidden groups before `g`). -/
def slotNat (k m r g : ℕ) : Bool × ℕ :=
  let rv := unrankSubset k m r
  let ia := (rv.filter (· < g)).length
  if g ∈ rv then (true, ia) else (false, g - ia)

/-- `slotNat` for the frozen child, typed. (The fallbacks are never used: `slot_bijective`.) -/
def slot (r : Fin NSETS) (g : Fin child.k) : Fin REVEALED ⊕ Fin child.j :=
  let p := slotNat child.k REVEALED r g
  if p.1 then (if h : p.2 < REVEALED then .inl ⟨p.2, h⟩ else .inl ⟨0, by decide⟩)
  else (if h : p.2 < child.j then .inr ⟨p.2, h⟩ else .inr ⟨0, by decide⟩)

/-- For every subset rank, `slot` is a bijection from the groups onto (revealed index ⊕ hidden index). -/
theorem slot_injective : ∀ r : Fin NSETS, Function.Injective (slot r) := by decide

theorem slot_surjective : ∀ r : Fin NSETS, Function.Surjective (slot r) := by decide

theorem slot_bijective (r : Fin NSETS) : Function.Bijective (slot r) :=
  ⟨slot_injective r, slot_surjective r⟩

/-- Distinct subset ranks reveal distinct groups. -/
theorem slot_pattern_injective : ∀ r r' : Fin NSETS,
    (∀ g, (slot r g).isLeft = (slot r' g).isLeft) → r = r' := by decide

/-- Every pattern with `j` hidden groups is the pattern of some subset rank. -/
theorem slot_pattern_surjective : ∀ f : Fin child.k → Bool, #{g | f g = true} = child.j →
    ∃ r : Fin NSETS, ∀ g, (slot r g).isRight = f g := by decide +kernel

/-! ### Assembly -/

variable {r : Fin NSETS}

/-- The group words of `(Rv, a, b)`: revealed group number `t` gets `a t`, hidden group number `t` gets `b t`. -/
def assemble (r : Fin NSETS) (b : Fin child.j → Fin child.w2) (a : Fin REVEALED → ChainTuple child)
    (g : Fin child.k) : GroupWord child :=
  match slot r g with
  | .inl t => .inl (a t)
  | .inr t => .inr (b t)

/-- Hidden distance read through a slot. -/
def hsel (b : Fin child.j → ℕ) : Fin REVEALED ⊕ Fin child.j → ℕ
  | .inl _ => 0
  | .inr t => b t

/-- The revealed-group function from its two values. -/
def pairFn (x y : ChainTuple child) : Fin REVEALED → ChainTuple child := fun t => if t.val = 0 then x else y

private theorem sum_over_slot (r : Fin NSETS) (h : Fin REVEALED ⊕ Fin child.j → ℕ) :
    ∑ g, h (slot r g) = ∑ x, h x :=
  Fintype.sum_equiv (Equiv.ofBijective _ (slot_bijective r)) _ _ (fun _ => rfl)

theorem assemble_isCodeword (r : Fin NSETS) (b : TupleSet child.j child.w2 child.dh)
    (a : Fin REVEALED → ChainTuple child) : IsCodeword child (assemble r b.1 a) := by
  constructor
  · have hc : ∀ r : Fin NSETS, #{g | (slot r g).isRight} = child.j := by decide
    refine Eq.trans ?_ (hc r)
    congr 1
    apply Finset.filter_congr
    intro g _
    unfold assemble
    split <;> simp_all
  · have : ∀ g, (assemble r b.1 a g).hdist = hsel (fun t => (b.1 t : ℕ)) (slot r g) := by
      intro g; simp only [assemble]; cases slot r g <;> rfl
    simp only [this]
    rw [sum_over_slot r, Fintype.sum_sum_type]
    simpa [hsel] using b.2

/-- The codeword of `(r_set, b, a_0, a_1)`. -/
def build (x : Fin NSETS × TupleSet child.j child.w2 child.dh × ChainTuple child × ChainTuple child) :
    Codeword child :=
  ⟨assemble x.1 x.2.1.1 (pairFn x.2.2.1 x.2.2.2), assemble_isCodeword x.1 x.2.1 _⟩

theorem build_bijective : Function.Bijective build := by
  constructor
  · rintro ⟨r, b, a0, a1⟩ ⟨r', b', a0', a1'⟩ h
    have hf : assemble r b.1 (pairFn a0 a1) = assemble r' b'.1 (pairFn a0' a1') := congr_arg Subtype.val h
    have hr : r = r' := by
      apply slot_pattern_injective
      intro g
      have := congr_arg Sum.isLeft (congr_fun hf g)
      simp only [assemble] at this
      cases h1 : slot r g <;> cases h2 : slot r' g <;> simp_all
    subst hr
    have hb : b = b' := by
      apply Subtype.ext; funext t
      obtain ⟨g, hg⟩ := slot_surjective r (.inr t)
      have := congr_fun hf g
      simp only [assemble, hg] at this
      exact Sum.inr.inj this
    have ha : ∀ t, pairFn a0 a1 t = pairFn a0' a1' t := by
      intro t
      obtain ⟨g, hg⟩ := slot_surjective r (.inl t)
      have := congr_fun hf g
      simp only [assemble, hg] at this
      exact Sum.inl.inj this
    have h0 := ha ⟨0, by decide⟩
    have h1 := ha ⟨1, by decide⟩
    simp only [pairFn] at h0 h1
    simp at h0 h1
    subst hb h0 h1; rfl
  · intro c
    obtain ⟨r, hr⟩ := slot_pattern_surjective (fun g => (c.1 g).isRight) (by
      have := c.2.1; simpa using this)
    let e := Equiv.ofBijective _ (slot_bijective r)
    have hright : ∀ t, (c.1 (e.symm (.inr t))).isRight = true := by
      intro t; rw [← hr, show slot r (e.symm (.inr t)) = .inr t from e.apply_symm_apply _]; rfl
    have hleft : ∀ t, (c.1 (e.symm (.inl t))).isLeft = true := by
      intro t
      have := hr (e.symm (.inl t))
      rw [show slot r (e.symm (.inl t)) = .inl t from e.apply_symm_apply _] at this
      simpa using this.symm
    let bf : Fin child.j → Fin child.w2 := fun t => (c.1 (e.symm (.inr t))).getRight (hright t)
    let af : Fin REVEALED → ChainTuple child := fun t => (c.1 (e.symm (.inl t))).getLeft (hleft t)
    have hcg : ∀ g, c.1 g = assemble r bf af g := by
      intro g
      have hg : e.symm (slot r g) = g := e.symm_apply_apply g
      simp only [assemble]
      cases hs : slot r g with
      | inl t =>
        rw [hs] at hg
        simp only [af, hg, Sum.inl_getLeft]
      | inr t =>
        rw [hs] at hg
        simp only [bf, hg, Sum.inr_getRight]
    have hbsum : ∑ t, (bf t : ℕ) = child.dh := by
      rw [← c.2.2]
      have : ∀ g, (c.1 g).hdist = hsel (fun t => (bf t : ℕ)) (slot r g) := by
        intro g; rw [hcg g]; simp only [assemble]; cases slot r g <;> rfl
      simp only [this]
      rw [sum_over_slot r, Fintype.sum_sum_type]
      simp [hsel]
    refine ⟨⟨r, ⟨bf, hbsum⟩, af ⟨0, by decide⟩, af ⟨1, by decide⟩⟩, Subtype.ext (funext fun g => ?_)⟩
    show assemble r bf (pairFn (af ⟨0, by decide⟩) (af ⟨1, by decide⟩)) g = c.1 g
    rw [hcg g]
    have : pairFn (af ⟨0, by decide⟩) (af ⟨1, by decide⟩) = af := by
      funext t
      have ht : t.val < 2 := t.isLt
      simp only [pairFn]
      split_ifs with h
      · congr 1; exact Fin.ext h.symm
      · congr 1; apply Fin.ext; simp only; omega
    rw [this]

/-! ### Mixed-radix split of the rank -/

/-- `x ↦ (x mod a, x div a)`. -/
def splitLow {a b : ℕ} (x : Fin (a * b)) : Fin a × Fin b :=
  (⟨x % a, Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt x.isLt))⟩,
    ⟨x / a, Nat.div_lt_of_lt_mul x.isLt⟩)

theorem splitLow_bijective (a b : ℕ) : Function.Bijective (@splitLow a b) := by
  constructor
  · intro x y h
    simp only [splitLow, Prod.mk.injEq, Fin.mk.injEq] at h
    apply Fin.ext
    rw [← Nat.mod_add_div x.val a, ← Nat.mod_add_div y.val a, h.1, h.2]
  · rintro ⟨i, j⟩
    have hlt : i.val + a * j.val < a * b := by
      have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt j.isLt)
      rw [Nat.mul_succ] at this; omega
    refine ⟨⟨i.val + a * j.val, hlt⟩, ?_⟩
    simp only [splitLow, Prod.mk.injEq]
    constructor
    · apply Fin.ext; simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    · apply Fin.ext
      simp only
      rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt, zero_add]

/-- The digits `(r_set, r_h, r_a0, r_a1)` of a rank (SPEC 5.2: `r_set = ρ mod C(k,m)`, then
`r_h = ρ mod n_h` of the quotient, then each `r_a = ρ mod n_g` of the quotient). -/
def rankDigits (ρ : Fin CODEWORDS) : Fin NSETS × Fin NH × Fin NG × Fin NG :=
  let x := splitLow (Fin.cast codewords_split ρ)
  let y := splitLow x.2
  (x.1, y.1, splitLow y.2)

theorem rankDigits_bijective : Function.Bijective rankDigits := by
  have h1 : Function.Bijective (Fin.cast codewords_split) := (finCongr codewords_split).bijective
  have h2 := (Function.Bijective.prodMap (Function.bijective_id (α := Fin NSETS))
    (Function.Bijective.prodMap (Function.bijective_id (α := Fin NH)) (splitLow_bijective NG NG)))
  have h3 := (Function.Bijective.prodMap (Function.bijective_id (α := Fin NSETS))
    (splitLow_bijective NH (NG * NG)))
  have := h2.comp (h3.comp ((splitLow_bijective NSETS (NH * (NG * NG))).comp h1))
  exact this

/-! ### `UNRANK_CODEWORD` -/

/-- `UNRANK_CODEWORD(ρ)` for `0 ≤ ρ < |C|` (SPEC 5.2). -/
def unrankCodeword (ρ : Fin CODEWORDS) : Codeword child :=
  let d := rankDigits ρ
  build (d.1, unrankTupleT child.j child.w2 child.dh d.2.1, unrankTupleT child.s child.w child.dg d.2.2.1,
    unrankTupleT child.s child.w child.dg d.2.2.2)

/-- `UNRANK_CODEWORD` is a bijection from `[0, |C|)` onto the codewords of the frozen child. -/
theorem unrankCodeword_bijective : Function.Bijective unrankCodeword := by
  have ht := Function.Bijective.prodMap (Function.bijective_id (α := Fin NSETS))
    (Function.Bijective.prodMap (unrankTupleT_bijective child.j child.w2 child.dh)
      (Function.Bijective.prodMap (unrankTupleT_bijective child.s child.w child.dg)
        (unrankTupleT_bijective child.s child.w child.dg)))
  exact build_bijective.comp (ht.comp rankDigits_bijective)

/-- The codewords of the frozen child number `|C|`. -/
theorem card_codeword : Nat.card (Codeword child) = CODEWORDS := by
  rw [← Nat.card_eq_of_bijective _ unrankCodeword_bijective, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The codeword as the reference prints it: per group, `(true, a_g)` (revealed, chain distances) or
`(false, [b_g])` (hidden, group-chain distance). -/
def codewordView (c : Codeword child) : List (Bool × List ℕ) :=
  (List.finRange child.k).map fun g =>
    match c.1 g with
    | .inl a => (true, (List.finRange child.s).map fun i => (a.1 i : ℕ))
    | .inr b => (false, [(b : ℕ)])

end ShrincsGolfCandidate.BigRung.Spec

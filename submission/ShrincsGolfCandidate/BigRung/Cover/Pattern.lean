/-
K3 kill test (cover certificate), from Lemma 1 to numbers.

* `card_codeword`: `|C| = C(k,j) * n_g^(k-j) * n_h`.
* `Acanon_self`: the inclusion-exclusion term in which every coordinate is constrained vanishes.
* `kron_pow`, `coverCount_eq_kron`: the sum over the hidden/revealed patterns of the `k` groups is read off as
  digits of ONE `k`-th power of a natural number (multivariate Kronecker substitution), so that the kernel never
  enumerates patterns.
-/
import Mathlib.Algebra.BigOperators.Fin
import ShrincsGolfCandidate.BigRung.Cover.Reduce
import ShrincsGolfCandidate.BigRung.Cover.Kron

namespace ShrincsGolfCandidate.BigRung.Cover

open Finset Polynomial
open scoped Classical

variable {P : Params} {x : ℕ}

/-! ### Sizes of the tables and of the codeword set -/

/-- `n_g`: the number of `s`-tuples in `[0, w)` with sum `d`. -/
theorem card_tuple (s w d : ℕ) :
    Fintype.card {a : Fin s → Fin w // ∑ i, (a i : ℕ) = d} = (geom w ^ s).coeff d := by
  have h := (rowFam_tuple s w d ∅).2 (fun _ => ∅) (by simp)
  have he : cfilter (fun y : {a : Fin s → Fin w // ∑ i, (a i : ℕ) = d} =>
      ∀ g ∈ (∅ : Finset (Fin s)), (y.1 g : ℕ) ∈ (∅ : Finset ℕ)) univ = univ := by
    ext y
    simp [mem_cfilter]
  rw [he, Finset.card_univ, Finset.prod_empty, one_mul, Finset.card_empty, Nat.sub_zero] at h
  exact h

/-- The number of skeleton rows with a given set of hidden groups. -/
theorem card_ORow (P : Params) (f : Fin P.k → Bool) :
    #(ORow P f) = (geom P.w2 ^ #{g | f g = true}).coeff P.dh := by
  have h := (rowFam_orow P f ∅ (by simp)).2 (fun _ => ∅) (by simp)
  have he : cfilter (fun r : Fin P.k → Option (Fin P.w2) =>
      ∀ g ∈ (∅ : Finset (Fin P.k)), odist (r g) ∈ (∅ : Finset ℕ)) (ORow P f) = ORow P f := by
    ext y
    simp [mem_cfilter]
  rw [he, Finset.prod_empty, one_mul, Finset.card_empty, Nat.sub_zero] at h
  exact h

/-- The inclusion-exclusion term with all `n` coordinates constrained is zero: `c ≥ 1` rows cannot all be strictly
below the target on every coordinate when the totals are equal. -/
theorem Acanon_self (n w d c : ℕ) (hn : 0 < n) (hc : 0 < c) : Acanon n w d n c = 0 := by
  have hfam := rowFam_tuple n w d (univ : Finset (Fin n))
  have hcard : #(univ : Finset (Fin n)) = n := by simp
  rw [hcard] at hfam
  have h := sum_rowFam hfam c
  rw [hcard] at h
  unfold Acanon
  rw [← h]
  refine Finset.sum_eq_zero fun a' _ => ?_
  have hz : ((∏ g ∈ (univ : Finset (Fin n)), geom (a'.1 g : ℕ)) * geom w ^ (n - n)).coeff d = 0 := by
    rw [← hfam.card_lt (fun g => (a'.1 g : ℕ)) (fun g _ => (a'.1 g).2), Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_cfilter] at ha
    have hlt : ∑ i, (a.1 i : ℕ) < ∑ i, (a'.1 i : ℕ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun i hi => ha.2 i hi)
    rw [a.2, a'.2] at hlt
    exact lt_irrefl _ hlt
  rw [hz, zero_pow (Nat.pos_iff_ne_zero.1 hc)]

theorem card_boolvec (k j : ℕ) : #{f : Fin k → Bool | #{g | f g = true} = j} = k.choose j := by
  have hc : #(powersetCard j (univ : Finset (Fin k))) = k.choose j := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hc]
  refine Finset.card_bij (fun f _ => univ.filter fun g => f g = true) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by simpa using hf.2⟩
  · intro f _ f' _ h
    funext g
    have : g ∈ univ.filter (fun g => f g = true) ↔ g ∈ univ.filter (fun g => f' g = true) := by rw [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Bool.eq_iff_iff.2 this
  · intro J hJ
    rw [Finset.mem_powersetCard] at hJ
    have hfil : (univ.filter fun g => decide (g ∈ J) = true) = J := by
      ext g
      simp
    refine ⟨fun g => decide (g ∈ J), ?_, hfil⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hfil]; exact hJ.2⟩

/-- The number of valid skeleton rows. -/
theorem card_VR (P : Params) : #(VR P) = P.k.choose P.j * (geom P.w2 ^ P.j).coeff P.dh := by
  have hmaps : Set.MapsTo (fun (r : Fin P.k → Option (Fin P.w2)) g => (r g).isSome) ↑(VR P)
      ↑({f : Fin P.k → Bool | #{g | f g = true} = P.j} : Finset (Fin P.k → Bool)) := by
    intro r hr
    have hr' : ValidSk P r := by simpa [VR] using hr
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hr'.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ← card_boolvec, Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Finset.mem_filter] at hf
  rw [one_mul, ← hf.2, ← card_ORow]
  congr 1
  ext r
  rw [Finset.mem_filter, mem_ORow]
  constructor
  · rintro ⟨hr, hs⟩
    have hr' : ValidSk P r := by simpa [VR] using hr
    exact ⟨fun g => congr_fun hs g, hr'.2⟩
  · rintro ⟨h1, h2⟩
    have hfun : (fun g => (r g).isSome) = f := funext h1
    refine ⟨?_, hfun⟩
    have : ValidSk P r := ⟨by rw [← hf.2, ← hfun], h2⟩
    simpa [VR] using this

/-- `|C| = C(k,j) * n_g^(k-j) * n_h`. -/
theorem card_codeword (P : Params) :
    Nat.card (Codeword P)
      = P.k.choose P.j * (geom P.w2 ^ P.j).coeff P.dh * Fintype.card (ChainTuple P) ^ (P.k - P.j) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmaps : Set.MapsTo (fun (c : Fin P.k → GroupWord P) g => sk (c g))
      ↑(univ.filter (IsCodeword P)) ↑(VR P) := by
    intro c hc
    have hc' : IsCodeword P c := by simpa using hc
    have : ValidSk P (fun g => sk (c g)) := (isCodeword_iff c).1 hc'
    simpa [VR] using this
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ← card_VR, Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : ValidSk P r := by simpa [VR] using hr
  have hfib : {c ∈ univ.filter (IsCodeword P) | (fun g => sk (c g)) = r}
      = Fintype.piFinset (fun g => (fibS (r g) : Finset (GroupWord P))) := by
    ext c
    rw [Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨-, hs⟩ g
      exact mem_fibS.2 (congr_fun hs g)
    · intro h
      have hs : (fun g => sk (c g)) = r := funext fun g => mem_fibS.1 (h g)
      exact ⟨⟨Finset.mem_univ _, (isCodeword_iff c).2 (hs ▸ hr')⟩, hs⟩
  rw [hfib, Fintype.card_piFinset, prod_card_fibS, one_mul]
  congr 1
  -- the number of revealed groups of a valid row
  unfold nrevO
  have hcompl : (univ.filter fun g => r g = none) = (univ.filter fun g => (r g).isSome = true)ᶜ := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    cases r g <;> simp
  rw [hcompl, Finset.card_compl, Fintype.card_fin, hr'.1]

/-! ### Kronecker substitution for the pattern sum -/

/-- The digits of the `k`-th power of `∑_a W a * B^(enc a)` are the sums of `∏_g W (F g)` over the `k`-tuples `F`
with a prescribed total `∑_g enc (F g)`, as soon as `B` exceeds `(∑_a W a)^k`. -/
theorem kron_pow {α : Type*} [Fintype α] [DecidableEq α] (W enc : α → ℕ) (k B : ℕ)
    (hB : (∑ a, W a) ^ k < B) (E : ℕ) :
    digit B E ((∑ a, W a * B ^ enc a) ^ k)
      = ∑ F : Fin k → α with ∑ g, enc (F g) = E, ∏ g, W (F g) := by
  have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  have h1 : (∑ a, W a * B ^ enc a) ^ k
      = ∑ F : Fin k → α, (∏ g, W (F g)) * B ^ (∑ g, enc (F g)) := by
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  let N0 := (∑ F : Fin k → α, ∑ g, enc (F g)) + 1
  have hlt : ∀ F : Fin k → α, ∑ g, enc (F g) < N0 := by
    intro F
    exact Nat.lt_succ_of_le (Finset.single_le_sum (f := fun F : Fin k → α => ∑ g, enc (F g))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ F))
  have h2 : ∑ F : Fin k → α, (∏ g, W (F g)) * B ^ (∑ g, enc (F g))
      = ∑ i ∈ range N0, (∑ F : Fin k → α with ∑ g, enc (F g) = i, ∏ g, W (F g)) * B ^ i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun F : Fin k → α => ∑ g, enc (F g)) (t := range N0)
      (fun F _ => Finset.mem_range.2 (hlt F))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun F hF => ?_
    rw [(Finset.mem_filter.1 hF).2]
  have hbound : ∀ i, (∑ F : Fin k → α with ∑ g, enc (F g) = i, ∏ g, W (F g)) < B := by
    intro i
    refine lt_of_le_of_lt ?_ hB
    rw [Fintype.sum_pow]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [h1, h2, digit_sum B hBpos E N0 _ hbound]
  by_cases h : E < N0
  · rw [if_pos h]
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun F hF => ?_
    exact absurd ((Finset.mem_filter.1 hF).2 ▸ hlt F) h

/-- The number with digits `a 0, ..., a (x-1), b, c` in base `M`. -/
def pos3 (M : ℕ) {x : ℕ} (a : Fin x → ℕ) (b c : ℕ) : ℕ :=
  ∑ t : Fin x, a t * M ^ (t : ℕ) + b * M ^ x + c * M ^ (x + 1)

theorem pos3_inj (M : ℕ) (hM : 0 < M) {x : ℕ} (a a' : Fin x → ℕ) (b b' c c' : ℕ)
    (ha : ∀ t, a t < M) (hb : b < M) (hc : c < M) (ha' : ∀ t, a' t < M) (hb' : b' < M) (hc' : c' < M)
    (h : pos3 M a b c = pos3 M a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  let fA : (Fin x → ℕ) → ℕ → ℕ → ℕ → ℕ := fun a b c i =>
    if hi : i < x then a ⟨i, hi⟩ else if i = x then b else if i = x + 1 then c else 0
  have hsum : ∀ (a : Fin x → ℕ) (b c : ℕ), pos3 M a b c = ∑ i ∈ range (x + 2), fA a b c i * M ^ i := by
    intro a b c
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range]
    unfold pos3
    have e1 : ∀ t : Fin x, fA a b c (t : ℕ) = a t := fun t => by simp only [fA, dif_pos t.2, Fin.eta]
    have e2 : fA a b c x = b := by simp [fA]
    have e3 : fA a b c (x + 1) = c := by simp [fA]
    simp only [e1, e2, e3]
  have hlt : ∀ (a : Fin x → ℕ) (b c : ℕ), (∀ t, a t < M) → b < M → c < M → ∀ i, fA a b c i < M := by
    intro a b c ha hb hc i
    simp only [fA]
    split_ifs
    · exact ha _
    · exact hb
    · exact hc
    · exact hM
  have hdig : ∀ i, i < x + 2 → fA a b c i = fA a' b' c' i := by
    intro i hi
    have e1 := digit_sum M hM i (x + 2) (fA a b c) (hlt a b c ha hb hc)
    have e2 := digit_sum M hM i (x + 2) (fA a' b' c') (hlt a' b' c' ha' hb' hc')
    rw [if_pos hi, ← hsum] at e1 e2
    rw [← e1, ← e2, h]
  refine ⟨funext fun t => ?_, ?_, ?_⟩
  · have := hdig t (by omega)
    simpa only [fA, dif_pos t.2, Fin.eta] using this
  · have := hdig x (by omega)
    simpa [fA] using this
  · have := hdig (x + 1) (by omega)
    simpa [fA] using this

/-- Sum over all Boolean vectors of length `n` of a function of three statistics of the vector: the number of
`false` entries, the number `∑_t [f t] M^t`, and whether all entries are `true`.  Kernel-evaluable (`2^n` leaves). -/
def bvSum (M : ℕ) (Ψ : ℕ → ℕ → Bool → ℕ) : ℕ → ℕ → ℕ → Bool → ℕ
  | 0, c, e, a => Ψ c e a
  | n + 1, c, e, a => bvSum M Ψ n (c + 1) e false + bvSum M Ψ n c (e + M ^ n) a

theorem snoc_card_false {n : ℕ} (g : Fin n → Bool) (b : Bool) :
    #{t : Fin (n + 1) | (Fin.snoc g b : Fin (n + 1) → Bool) t = false}
      = #{t | g t = false} + (if b = false then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp

theorem snoc_sum_toNat {n : ℕ} (M : ℕ) (g : Fin n → Bool) (b : Bool) :
    ∑ t : Fin (n + 1), ((Fin.snoc g b : Fin (n + 1) → Bool) t).toNat * M ^ (t : ℕ)
      = ∑ t : Fin n, (g t).toNat * M ^ (t : ℕ) + b.toNat * M ^ n := by
  rw [Fin.sum_univ_castSucc]
  simp

theorem snoc_all_true {n : ℕ} (g : Fin n → Bool) (b : Bool) :
    (∀ t : Fin (n + 1), (Fin.snoc g b : Fin (n + 1) → Bool) t = true) ↔ (∀ t, g t = true) ∧ b = true := by
  rw [Fin.forall_fin_succ']
  simp

theorem bvSum_eq (M : ℕ) (Ψ : ℕ → ℕ → Bool → ℕ) : ∀ (n c e : ℕ) (a : Bool),
    ∑ f : Fin n → Bool, Ψ (c + #{t | f t = false}) (e + ∑ t, (f t).toNat * M ^ (t : ℕ))
        (a && decide (∀ t, f t = true))
      = bvSum M Ψ n c e a := by
  intro n
  induction n with
  | zero =>
    intro c e a
    simp [bvSum]
  | succ n ih =>
    intro c e a
    rw [bvSum, ← ih (c + 1) e false, ← ih c (e + M ^ n) a,
      ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool)), Fintype.sum_prod_type,
      Fintype.sum_bool, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun g _ => ?_
      have h1 := snoc_card_false g false
      have h2 := snoc_sum_toNat M g false
      have h3 := snoc_all_true g false
      simp only [Fin.snocEquiv_apply] at *
      rw [h1, h2]
      simp [h3, add_assoc, add_comm]
    · refine Finset.sum_congr rfl fun g _ => ?_
      have h1 := snoc_card_false g true
      have h2 := snoc_sum_toNat M g true
      have h3 := snoc_all_true g true
      simp only [Fin.snocEquiv_apply] at *
      rw [h1, h2]
      simp [h3, add_assoc, add_comm]

/-! ### The cover count as digits of one power -/

/-- Per-group factor as a natural number: `N^c` if the target hides the group, `Dtab c` if it reveals it. -/
def Wfun (N : ℕ) (Dtab : ℕ → ℕ) (c : ℕ) (b : Bool) : ℕ := if b = true then N ^ c else Dtab c

/-- The pattern polynomial `∑_p W(p) * Y^(exponent of p)` at `Y = B`: one term per hidden/revealed pattern of a
group (`2^(x+1)` patterns).  The exponent records, in base `M`, in which signatures the group is hidden, whether
the target hides it, and whether it is hidden throughout.  Kernel-evaluable. -/
def wpoly (M N : ℕ) (Dtab : ℕ → ℕ) (x B : ℕ) : ℕ :=
  bvSum M (fun c e a => Wfun N Dtab c false * B ^ e
    + Wfun N Dtab c true * B ^ (e + M ^ x + a.toNat * M ^ (x + 1))) x 0 0 true

/-- Exponent of a pattern. -/
def encP (M : ℕ) (p : Pat x) : ℕ :=
  pos3 M (fun t => (p.1 t).toNat) p.2.toNat (decide p.allHid).toNat

theorem wpoly_eq (M N : ℕ) (Dtab : ℕ → ℕ) (x B : ℕ) :
    ∑ p : Pat x, Wfun N Dtab p.nrev p.2 * B ^ encP M p = wpoly M N Dtab x B := by
  unfold wpoly
  rw [← bvSum_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_bool]
  have hn : ∀ b, Pat.nrev ((f, b) : Pat x) = #{t | f t = false} := fun b => rfl
  have he0 : encP M ((f, false) : Pat x) = ∑ t, (f t).toNat * M ^ (t : ℕ) := by
    simp [encP, pos3, Pat.allHid]
  have he1 : encP M ((f, true) : Pat x)
      = ∑ t, (f t).toNat * M ^ (t : ℕ) + M ^ x + (decide (∀ t, f t = true)).toNat * M ^ (x + 1) := by
    simp [encP, pos3, Pat.allHid]
  rw [hn, hn, he0, he1]
  simp [add_comm]

theorem wtZ_eq (P : Params) (N : ℕ) (Dtab : ℕ → ℕ) (hN : Fintype.card (ChainTuple P) = N)
    (hD0 : Dtab 0 = 0) (hD : ∀ c, 1 ≤ c → c ≤ x → domAlt P.s P.w P.dg P.s c = (Dtab c : ℤ))
    (p : Pat x) : wtZ P p = (Wfun N Dtab p.nrev p.2 : ℤ) := by
  unfold wtZ Wfun
  by_cases h2 : p.2 = true
  · rw [if_pos h2, if_pos h2, hN]
    push_cast
    rfl
  · rw [if_neg h2, if_neg h2]
    by_cases h0 : p.nrev = 0
    · rw [if_pos h0, h0, hD0]
      rfl
    · rw [if_neg h0]
      refine hD _ (Nat.one_le_iff_ne_zero.2 h0) ?_
      unfold Pat.nrev
      calc #{t | p.1 t = false} ≤ #(univ : Finset (Fin x)) := Finset.card_filter_le _ _
        _ = x := by simp

theorem sum_encP (M : ℕ) (F : Fin P.k → Pat x) :
    ∑ g, encP M (F g)
      = pos3 M (fun t => #{g | (F g).1 t = true}) #{g | (F g).2 = true} #{g | (F g).allHid} := by
  unfold encP pos3
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul,
    ← Finset.sum_mul]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      show ∑ g, ((F g).1 t).toNat = #{g | (F g).1 t = true}
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      cases (F g).1 t <;> rfl
    · congr 1
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      cases (F g).2 <;> rfl
  · congr 1
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : (F g).allHid <;> simp [h]

theorem target_eq (M j z x : ℕ) :
    j * geomN M (x + 1) + z * M ^ (x + 1) = pos3 M (fun _ : Fin x => j) j z := by
  unfold pos3
  rw [geomN_eq, eval_geom, Finset.sum_range_succ, mul_add, Finset.mul_sum, Finset.sum_range]

theorem sum_encP_eq_iff (hj : P.j ≤ P.k) (F : Fin P.k → Pat x) (z : ℕ) (hz : z ≤ P.j) :
    ∑ g, encP (P.k + 1) (F g) = P.j * geomN (P.k + 1) (x + 1) + z * (P.k + 1) ^ (x + 1)
      ↔ colsOK P F ∧ #{g | (F g).allHid} = z := by
  rw [sum_encP, target_eq]
  have hle : ∀ (p : Fin P.k → Prop) [DecidablePred p], #{g | p g} < P.k + 1 := fun p _ =>
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le (univ : Finset (Fin P.k)) p)
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := pos3_inj (P.k + 1) (Nat.succ_pos _) _ _ _ _ _ _ (fun t => hle _) (hle _)
      (hle _) (fun _ => by omega) (by omega) (by omega) h
    exact ⟨⟨fun t => congr_fun h1 t, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have : (fun t => #{g | (F g).1 t = true}) = fun _ : Fin x => P.j := funext h1
    rw [this, h2, h3]

/-- **The cover count as digits of one power.**  With `N = n_g` and `Dtab c` the dominated count of one revealed
group with `c` revealing signatures, the cover count is `∑_z E(z) * digit(z)`, where `E(z)` is the factor of the
hidden parts when `z` groups are hidden throughout and `digit(z)` is read off the `k`-th power of the pattern
polynomial at base `B`. -/
theorem coverCount_eq_kron (P : Params) (x N B : ℕ) (Dtab : ℕ → ℕ) (hj : P.j ≤ P.k)
    (hN : Fintype.card (ChainTuple P) = N) (hD0 : Dtab 0 = 0)
    (hD : ∀ c, 1 ≤ c → c ≤ x → domAlt P.s P.w P.dg P.s c = (Dtab c : ℤ))
    (hB : wpoly (P.k + 1) N Dtab x 1 ^ P.k < B) :
    (coverCount P x : ℤ) = ∑ z ∈ range (P.j + 1), domAlt P.j P.w2 P.dh z x *
      (digit B (P.j * geomN (P.k + 1) (x + 1) + z * (P.k + 1) ^ (x + 1))
        (wpoly (P.k + 1) N Dtab x B ^ P.k) : ℤ) := by
  rw [coverCount_eq_sum_patterns]
  let Wp : Pat x → ℕ := fun p => Wfun N Dtab p.nrev p.2
  have hW : ∀ p : Pat x, wtZ P p = (Wp p : ℤ) := wtZ_eq P N Dtab hN hD0 hD
  have hB' : (∑ p : Pat x, Wp p) ^ P.k < B := by
    have h := wpoly_eq (P.k + 1) N Dtab x 1
    simp only [one_pow, mul_one] at h
    rw [h]
    exact hB
  have hdig : ∀ z, z ≤ P.j →
      digit B (P.j * geomN (P.k + 1) (x + 1) + z * (P.k + 1) ^ (x + 1))
          (wpoly (P.k + 1) N Dtab x B ^ P.k)
        = ∑ F : Fin P.k → Pat x with (colsOK P F ∧ #{g | (F g).allHid} = z), ∏ g, Wp (F g) := by
    intro z hz
    rw [← wpoly_eq, kron_pow Wp (encP (P.k + 1)) P.k B hB']
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact sum_encP_eq_iff hj F z hz
  have hmaps : ∀ F ∈ (univ.filter (colsOK P) : Finset (Fin P.k → Pat x)),
      #{g | (F g).allHid} ∈ range (P.j + 1) := by
    intro F hF
    rw [Finset.mem_filter] at hF
    rw [Finset.mem_range, Nat.lt_succ_iff, ← hF.2.2]
    refine Finset.card_le_card fun g hg => ?_
    rw [Finset.mem_filter] at hg ⊢
    exact ⟨hg.1, hg.2.1⟩
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [hdig z (Nat.lt_succ_iff.1 (Finset.mem_range.1 hz)), Nat.cast_sum, Finset.mul_sum,
    Finset.filter_filter]
  refine Finset.sum_congr rfl fun F hF => ?_
  rw [(Finset.mem_filter.1 hF).2.2, Nat.cast_prod, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun g _ => hW (F g)

/-- The digit of the `k`-th power of the pattern polynomial that counts the pattern matrices in which every
signature and the target hide `j` groups and exactly `z` groups are hidden throughout (weighted by the per-group
factors).  All arguments are numerals in applications; kernel-evaluable. -/
def kronDigit (B M j x k N : ℕ) (Dtab : ℕ → ℕ) (z : ℕ) : ℕ :=
  digit B (j * geomN M (x + 1) + z * M ^ (x + 1)) (wpoly M N Dtab x B ^ k)

/-- The digits for `z = 0, ..., j` in one list, for a base `2^b`, extracted by shifts: the form that the kernel
evaluates (one `k`-th power, `j + 1` shifts). -/
def kronDigits2 (b M j x k N : ℕ) (Dtab : ℕ → ℕ) : List ℕ :=
  (List.range (j + 1)).map fun z =>
    digit2 b (j * geomN M (x + 1) + z * M ^ (x + 1)) (wpoly M N Dtab x (2 ^ b) ^ k)

theorem kronDigit_of_digits2 {b M j x k N : ℕ} {Dtab : ℕ → ℕ} {L : List ℕ}
    (h : kronDigits2 b M j x k N Dtab = L) (z : ℕ) (hz : z < j + 1) :
    kronDigit (2 ^ b) M j x k N Dtab z = L.getD z 0 := by
  subst h
  simp [kronDigits2, kronDigit, digit_two_pow, hz]

/-- `coverCount_eq_kron` with all parameters of the child as explicit numerals (the hypotheses `hP`, `hM` are
discharged by `rfl` for a concrete child). -/
theorem coverCount_eq_kron' (P : Params) (x N B : ℕ) (Dtab : ℕ → ℕ) (k s w dg j w2 dh M : ℕ)
    (hP : P = ⟨k, s, w, dg, j, w2, dh⟩) (hM : M = k + 1) (hj : j ≤ k)
    (hN : (geom w ^ s).coeff dg = N) (hD0 : Dtab 0 = 0)
    (hD : ∀ c, 1 ≤ c → c ≤ x → domAlt s w dg s c = (Dtab c : ℤ))
    (hB : wpoly M N Dtab x 1 ^ k < B) :
    (coverCount P x : ℤ)
      = ∑ z ∈ range (j + 1), domAlt j w2 dh z x * (kronDigit B M j x k N Dtab z : ℤ) := by
  subst hP hM
  exact coverCount_eq_kron _ x N B Dtab hj ((card_tuple s w dg).trans hN) hD0 hD hB

/-- `card_codeword` with explicit numerals. -/
theorem card_codeword' (P : Params) (k s w dg j w2 dh N Nh : ℕ)
    (hP : P = ⟨k, s, w, dg, j, w2, dh⟩) (hN : (geom w ^ s).coeff dg = N)
    (hNh : (geom w2 ^ j).coeff dh = Nh) :
    Nat.card (Codeword P) = k.choose j * Nh * N ^ (k - j) := by
  subst hP
  rw [card_codeword, hNh]
  congr 2
  exact (card_tuple s w dg).trans hN

end ShrincsGolfCandidate.BigRung.Cover

-- Modified 2026-12-18 by Kasimir for paired selections and their joint order bits.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.CodeWFireAct
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Pi
set_option debug.skipKernelTC true

/-! # Firewall: coverage states for a target with zero path (`CodeWFireSt.lean`, copy of `S2795/FireSt.lean`)

A state says, for every round, level and sibling, whether a known child is enough (`pr` false) or a signature must open it. The steps of
the proof go from true to direct coverage, sibling by sibling. Some levels (`ao`) must be met by a signature of the target's own owner.
`Cv.keep`: changing signatures that have no part in the coverage keeps it, up to holes `HL` (levels) and `HS` (siblings). -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW.Paired (Selection fields leaf_def digit_fix fresh fresh_eq fresh_l fresh_w fresh_u)

variable {ι : Type*} {U : Nat}

/-- Target with owner 0 and leaf 0 in every round. -/
def Zt (t : Selection) : Prop := t.u = 0 ∧ ∀ r, t.lf r = 0

theorem Zt.leaf {t : Selection} (h : Zt t) (r : Nat) : t.leaf r = 0 := by
  rw [leaf_def]; split_ifs
  · rw [h.2]; rfl
  · rfl

theorem Zt.owner {t : Selection} (h : Zt t) (U : Nat) : ∀ r ≤ 15, View.owner U t r = 0
  | 0, _ => by rw [owner_zero, h.1]; exact Nat.zero_mod _
  | r + 1, hr => by rw [owner_succ _ _ hr, h.owner U r (by omega), h.leaf]; simp [child]

theorem child0 (r x : Nat) (hx : x < 2 ^ roundL r) : child r 0 x = x := by
  have : 2 ^ roundL r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (roundL_le r).2
  unfold child; rw [Nat.zero_mul, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)

theorem known_last (S : Set Selection) (o : Nat) : View.known U S 14 o ↔ View.opened U S 14 o := Iff.rfl
theorem known_iff (S : Set Selection) {r : Nat} (hr : r < 14) (o : Nat) :
    View.known U S r o ↔ View.opened U S r o ∨ ∀ x < 2 ^ roundL r, View.known U S (r + 1) (child r o x) := by
  unfold View.known
  rw [show 14 - r = (13 - r) + 1 by omega, show 14 - (r + 1) = 13 - r by omega, View.knownRev, show 13 - (13 - r) = r by omega]

theorem op_iff {H : ι → Selection} {r o : Nat} : View.opened U (Set.range H) r o ↔ ∃ i, View.owner U (H i) r = o := by
  unfold View.opened; constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩; exact ⟨i, h⟩
  · rintro ⟨i, h⟩; exact ⟨_, ⟨i, rfl⟩, h⟩

structure Aim where
  val : Selection
  sz : Nat
  book : Nat

instance : Coe Aim Selection := ⟨Aim.val⟩

variable {t : Aim}

theorem fixed_wd {c c' : Selection} (h : c'.wd = c.wd) (u w r d : Nat) :
    Fixed.digit u w c' r d = Fixed.digit u w c r d := by
  unfold Fixed.digit; rw [Paired.fixed_w h]

theorem fixed_congr {c c' : Selection} {r : Nat} (hl : c'.leaf r = c.leaf r) (h : c'.wd = c.wd)
    (d : Nat) : Fixed.test t.sz t.book r d t c' ↔ Fixed.test t.sz t.book r d t c := by
  unfold Fixed.test; rw [hl, fixed_wd h]

theorem fixed_act (s c : Selection) (u w r d : Nat) :
    Fixed.digit u w (act s c) r d = Fixed.digit u w c r d := rfl

/-- Level `d` of round `r` is met by a signature of the target's owner. -/
def Amet (U : Nat) (t : Aim) (H : ι → Selection) (r d : Nat) : Prop := ∃ i, View.owner U (H i) r = 0 ∧ Fixed.test t.sz t.book r d t (H i)

/-- Leaves below the sibling node of leaf 0 at level `d`. -/
def blk (L d x : Nat) : Prop := agr L d 0 x ∧ ¬ agr L (d + 1) 0 x

open Classical in
def Cv (U : Nat) (t : Aim) (pr ao HL HS : Nat → Nat → Prop) (H : ι → Selection) : Prop :=
  (∀ r < 14, ∀ d < roundL r, HL r d ∨ Amet U t H r d ∨ (¬ ao r d ∧ ∀ x < 2 ^ roundL r, blk (roundL r) d x →
    HS r x ∨ if pr r x then View.opened U (Set.range H) (r + 1) x else View.known U (Set.range H) (r + 1) x)) ∧
  ∀ d < 3, ∃ i, View.owner U (H i) 14 = 0 ∧ (View.meets 14 d t (H i) ∨ d = 2 ∧ View.leafSent t (H i))

/-- Changing `c` to `c'` keeps every relevant part: owners in `Rel`, and what `c` does for the target's own owners outside `HL`. -/
structure Kp (U : Nat) (t : Aim) (HL Rel : Nat → Nat → Prop) (c c' : Selection) : Prop where
  rel : ∀ r o, 1 ≤ r → r ≤ 14 → Rel r o → View.owner U c r = o → View.owner U c' r = o
  a : ∀ r < 14, ∀ d < roundL r, ¬ HL r d → View.owner U c r = 0 → Fixed.test t.sz t.book r d t c → View.owner U c' r = 0 ∧ Fixed.test t.sz t.book r d t c'
  a14 : View.owner U c 14 = 0 → View.owner U c' 14 = 0
  l14 : c'.leaf 14 = c.leaf 14
  wd : c'.wd = c.wd

theorem Kp.refl (HL Rel : Nat → Nat → Prop) (c : Selection) : Kp U t HL Rel c c :=
  ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h h' => ⟨h, h'⟩, id, rfl, rfl⟩

theorem digit_wd {c c' : Selection} (h : c'.wd = c.wd) (r d : Nat) : c'.digit r d = c.digit r d := by
  rw [digit_fix, digit_fix, Paired.fixed_w h]

theorem meets_congr {t : Selection} {c c' : Selection} {r : Nat} (hl : c'.leaf r = c.leaf r) (h : c'.wd = c.wd) (d : Nat) : View.meets r d t c' ↔ View.meets r d t c := by
  unfold View.meets; rw [hl, digit_wd h]

theorem known_keep {H H' : ι → Selection} {ρ : Nat} {Rel : Nat → Nat → Prop}
    (hk : ∀ i r o, 1 ≤ r → r ≤ 14 → Rel r o → View.owner U (H i) r = o → View.owner U (H' i) r = o)
    (hcl : ∀ r, ρ ≤ r → r < 14 → ∀ o, Rel r o → ¬ View.opened U (Set.range H) r o → View.known U (Set.range H) r o → ∀ x < 2 ^ roundL r, Rel (r + 1) (child r o x)) :
    ∀ k r o, r + k = 14 → 1 ≤ r → ρ ≤ r → Rel r o → View.known U (Set.range H) r o → View.known U (Set.range H') r o := by
  have hop : ∀ r o, 1 ≤ r → r ≤ 14 → Rel r o → View.opened U (Set.range H) r o → View.opened U (Set.range H') r o := fun r o h1 h2 h3 h => by
    obtain ⟨i, hi⟩ := op_iff.mp h
    exact op_iff.mpr ⟨i, hk i r o h1 h2 h3 hi⟩
  intro k
  induction k with
  | zero => intro r o hr h1 _ h2 h; obtain rfl : r = 14 := by omega
            exact hop _ _ h1 le_rfl h2 h
  | succ k ih =>
    intro r o hr h1 hρ h2 h
    by_cases ho : View.opened U (Set.range H) r o
    · exact View.opened_known (by omega) (hop _ _ h1 (by omega) h2 ho)
    · have hc := hcl r hρ (by omega) o h2 ho h
      rcases (known_iff _ (by omega) _).mp h with h | h
      · exact absurd h ho
      · exact (known_iff _ (by omega) _).mpr (.inr fun x hx => ih _ _ (by omega) (by omega) (by omega) (hc x hx) (h x hx))

theorem Cv.keep (ρ : Nat) {pr ao HL HS Rel : Nat → Nat → Prop} {H H' : ι → Selection} (h : Cv U t pr ao (fun _ _ => False) (fun _ _ => False) H)
    (hk : ∀ i, Kp U t HL Rel (H i) (H' i))
    (hcl : ∀ r, ρ ≤ r → r < 14 → ∀ o, Rel r o → ¬ View.opened U (Set.range H) r o → View.known U (Set.range H) r o → ∀ x < 2 ^ roundL r, Rel (r + 1) (child r o x))
    (hs : ∀ r < 14, ∀ d < roundL r, ¬ HL r d → ¬ ao r d → ∀ x < 2 ^ roundL r, blk (roundL r) d x → HS r x ∨ (Rel (r + 1) x ∧ (pr r x ∨ ρ ≤ r + 1))) :
    Cv U t pr ao HL HS H' := by
  refine ⟨fun r hr d hd => ?_, fun d hd => ?_⟩
  · by_cases hL : HL r d
    · exact .inl hL
    refine .inr ?_
    rcases h.1 r hr d hd with h1 | ⟨i, h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.elim
    · exact .inl ⟨i, (hk i).a r hr d hd hL h1 h2⟩
    · refine .inr ⟨h1, fun x hx hb => ?_⟩
      rcases hs r hr d hd hL h1 x hx hb with h3 | ⟨h3, h5⟩
      · exact .inl h3
      refine .inr ?_
      have h4 := (h2 x hx hb).resolve_left id
      split_ifs with hp
      · rw [if_pos hp] at h4
        obtain ⟨i, hi⟩ := op_iff.mp h4
        exact op_iff.mpr ⟨i, (hk i).rel _ _ (by omega) (by omega) h3 hi⟩
      · rw [if_neg hp] at h4
        exact known_keep (fun i => (hk i).rel) hcl (13 - r) _ _ (by omega) (by omega) (h5.resolve_left hp) h3 h4
  · obtain ⟨i, h1, h2⟩ := h.2 d hd
    refine ⟨i, (hk i).a14 h1, ?_⟩
    rw [meets_congr (hk i).l14 (hk i).wd]
    unfold View.leafSent at h2 ⊢
    rwa [(hk i).l14, digit_wd (hk i).wd]

/-- Filling the holes with one more signature `f`. -/
theorem Cv.fill {n : Nat} {pr ao HL HS pr' ao' : Nat → Nat → Prop} {H : Fin n → Selection} {f : Selection} (h : Cv U t pr ao HL HS H)
    (hpr : ∀ r < 14, ∀ d < roundL r, ¬ HL r d → ∀ x < 2 ^ roundL r, pr' r x → pr r x ∨ HS r x)
    (hao : ∀ r d, ao' r d → ao r d ∨ HL r d)
    (hL : ∀ r < 14, ∀ d < roundL r, HL r d → View.owner U f r = 0 ∧ Fixed.test t.sz t.book r d t f)
    (hS : ∀ r < 14, ∀ x < 2 ^ roundL r, HS r x → View.owner U f (r + 1) = x) :
    Cv U t pr' ao' (fun _ _ => False) (fun _ _ => False) (Fin.cons f H : Fin (n + 1) → Selection) := by
  have hsub : Set.range H ⊆ Set.range (Fin.cons f H : Fin (n + 1) → Selection) := by
    rintro _ ⟨i, rfl⟩; exact ⟨i.succ, by simp⟩
  have hopm : ∀ r o, View.opened U (Set.range H) r o → View.opened U (Set.range (Fin.cons f H : Fin (n + 1) → Selection)) r o :=
    fun r o ⟨c, hc, e⟩ => ⟨c, hsub hc, e⟩
  refine ⟨fun r hr d hd => .inr ?_, fun d hd => ?_⟩
  · by_cases hl : HL r d
    · exact .inl ⟨0, by simpa using hL r hr d hd hl⟩
    rcases h.1 r hr d hd with h1 | ⟨i, h1⟩ | ⟨h1, h2⟩
    · exact absurd h1 hl
    · exact .inl ⟨i.succ, by simpa using h1⟩
    · refine .inr ⟨fun ha => (hao r d ha).elim h1 hl, fun x hx hb => .inr ?_⟩
      have key : HS r x → View.opened U (Set.range (Fin.cons f H : Fin (n + 1) → Selection)) (r + 1) x := fun hs =>
        op_iff.mpr ⟨0, by simpa using hS r hr x hx hs⟩
      rcases h2 x hx hb with h3 | h3
      · split_ifs
        · exact key h3
        · exact View.opened_known (by omega) (key h3)
      · split_ifs with hp'
        · rcases hpr r hr d hd hl x hx hp' with hp | hs
          · rw [if_pos hp] at h3; exact hopm _ _ h3
          · exact key hs
        · split_ifs at h3 with hp
          · exact View.opened_known (by omega) (hopm _ _ h3)
          · exact View.knownRev_mono hsub _ _ h3
  · obtain ⟨i, h1⟩ := h.2 d hd
    exact ⟨i.succ, by simpa using h1⟩

theorem blk_zero {L d : Nat} (h : blk L d 0) : False := h.2 rfl
theorem not_blk_zero {L d x : Nat} (h : blk L d x) : x ≠ 0 := fun e => blk_zero (e ▸ h)

/-- Siblings before number `16 m + B` must be opened. Leaf 8 of round 1 waits: the level above it ends with `ao`. -/
def pr (c r x : Nat) : Prop := 16 * r + x < c ∧ ¬ (r = 1 ∧ x = 8)
/-- The first `e0` levels of round 0 and `e1` levels of round 1 must be met by the target's owner. -/
def ao (e0 e1 r d : Nat) : Prop := r = 0 ∧ d < e0 ∨ r = 1 ∧ d < e1
def no2 : Nat → Nat → Prop := fun _ _ => False

/-- The state: siblings up to `c`, levels `e0`, `e1`. -/
def St (U : Nat) (t : Aim) (c e0 e1 : Nat) (H : ι → Selection) : Prop := Cv U t (pr c) (ao e0 e1) no2 no2 H

end ShrincsGolfCandidate.CodeW.Fire

/-! # Firewall: counting signature lists (`CodeWFireCount.lean`, copy of `S2795/FireCount.lean`)

`cnt P` is the number of lists of `q` signatures with property `P`. A property that needs signatures with special owners is rare:
shift those owners (`shift_le`), and sum over the choices of the signatures (`classes_le`, `slots_le`). -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW.Paired (Selection fields leaf_def digit_fix fresh fresh_eq fresh_l fresh_w fresh_u)
open Finset
open scoped Classical
set_option linter.constructorNameAsVariable false

noncomputable def cnt {q : Nat} (P : (Fin q → Selection) → Prop) : ℚ := ((univ.filter P).card : ℚ)

theorem cnt_nonneg {q : Nat} (P : (Fin q → Selection) → Prop) : 0 ≤ cnt P := Nat.cast_nonneg _
theorem cnt_mono {q : Nat} {P P' : (Fin q → Selection) → Prop} (h : ∀ H, P H → P' H) : cnt P ≤ cnt P' := by
  unfold cnt; exact_mod_cast card_le_card fun H hH => by simpa using h H (by simpa using hH)
theorem cnt_or {q : Nat} {P P1 P2 : (Fin q → Selection) → Prop} (h : ∀ H, P H → P1 H ∨ P2 H) : cnt P ≤ cnt P1 + cnt P2 := by
  unfold cnt
  have : univ.filter P ⊆ univ.filter P1 ∪ univ.filter P2 := fun H hH => by
    simpa only [mem_union, mem_filter, mem_univ, true_and] using h H (by simpa using hH)
  exact_mod_cast (card_le_card this).trans (card_union_le _ _)

theorem mem_cnt {q : Nat} {P : (Fin q → Selection) → Prop} {H} : H ∈ univ.filter P ↔ P H := by rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
theorem cnt_zero {q : Nat} {P : (Fin q → Selection) → Prop} (h : ∀ H, ¬ P H) : cnt P = 0 := by
  unfold cnt; rw [Nat.cast_eq_zero, card_eq_zero]; exact eq_empty_of_forall_notMem fun H hH => h H (mem_cnt.mp hH)
theorem cnt_union {q : Nat} {T : Type*} (Ω : Finset T) {P : (Fin q → Selection) → Prop} (Q : T → (Fin q → Selection) → Prop)
    (h : ∀ H, P H → ∃ x ∈ Ω, Q x H) : cnt P ≤ ∑ x ∈ Ω, cnt (Q x) := by
  have : univ.filter P ⊆ Ω.biUnion fun x => univ.filter (Q x) := fun H hH => by
    obtain ⟨x, hx, hq⟩ := h H (mem_cnt.mp hH)
    exact mem_biUnion.mpr ⟨x, hx, mem_cnt.mpr hq⟩
  unfold cnt
  exact_mod_cast (card_le_card this).trans card_biUnion_le
theorem cnt_and {q : Nat} (P Q : (Fin q → Selection) → Prop) : cnt (fun H => P H ∧ Q H) = ∑ H ∈ univ.filter P, if Q H then 1 else 0 := by
  unfold cnt
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext H; rw [mem_cnt, mem_filter, mem_cnt]

/-- Shifting: `n i` shifts of signature `i` keep `P` as `P'`, and the shift can be read off the result. -/
theorem shift_le {q : Nat} (n : Fin q → Nat) (M : Fin q → Nat → Selection) (P P' : (Fin q → Selection) → Prop)
    (h1 : ∀ H, P H → ∀ e : Fin q → Nat, (∀ i, e i < n i) → P' fun i => act (M i (e i)) (H i))
    (h2 : ∀ H H', P H → P H' → ∀ i a b, a < n i → b < n i → act (M i a) (H i) = act (M i b) (H' i) → a = b) :
    cnt P * ∏ i, (n i : ℚ) ≤ cnt P' := by
  have : (univ.filter P).card * (Fintype.piFinset fun i => range (n i)).card ≤ (univ.filter P').card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun x i => act (M i (x.2 i)) (x.1 i)) ?_ ?_
    · rintro ⟨H, e⟩ h
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_range] at h ⊢
      exact h1 H h.1 e h.2
    · rintro ⟨H, e⟩ h ⟨H', e'⟩ h' heq
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_range] at h h'
      have he : e = e' := funext fun i => h2 H H' h.1 h'.1 i _ _ (h.2 i) (h'.2 i) (congrFun heq i)
      subst he
      exact Prod.ext (funext fun i => act_inj _ (congrFun heq i)) rfl
  rw [Fintype.card_piFinset] at this
  simp only [card_range] at this
  unfold cnt; exact_mod_cast this

theorem mk_zero (R : Nat) (c : Selection) : act (mk R 0) c = c := by
  have h0 : (mk R 0).u = 0 := by simp [mk]
  have h1 : ∀ r, (mk R 0).lf r = 0 := fun r => by simp [mk]
  refine fields ?_ ?_ (act_w _ _)
  · change fx (n := 6) (mk R 0).u c.u = c.u
    rw [h0]; exact Fin.ext (Nat.zero_xor _)
  · rw [act_l]
    funext r
    rw [h1]; exact Fin.ext (Nat.zero_xor _)

/-- Price of class `y` with `n` signatures: one signature of the direct kind, or five of the indirect kind. -/
def price (fd fi : Bool) (nd ni n : Nat) : ℚ := (if fd then (n : ℚ) / nd else 0) + if fi then (n.choose 5 : ℚ) / ni ^ 5 else 0

/-- Every class `lab y` has a signature with `A y`, or five with `I y`. -/
theorem classes_le {q k : Nat} (R nd ni : Nat) (hnd : 0 < nd) (hni : 0 < ni) (lab : Fin k → Nat) (hlab : Function.Injective lab) (cl : Selection → Nat)
    (fd fi : Fin k → Bool) (A I : Fin k → Selection → Prop) (P P' : (Fin q → Selection) → Prop) (b : ℚ)
    (hP : ∀ H, P H → ∀ y, (fd y = true ∧ ∃ i, cl (H i) = lab y ∧ A y (H i)) ∨
      (fi y = true ∧ 5 ≤ (univ.filter fun i => cl (H i) = lab y ∧ I y (H i)).card))
    (hcl : ∀ y c e, (A y c ∧ e < nd ∨ I y c ∧ e < ni) → cl (act (mk R e) c) = cl c)
    (hA : ∀ y c c' e e', A y c → A y c' → e < nd → e' < nd → act (mk R e) c = act (mk R e') c' → e = e')
    (hI : ∀ y c c' e e', I y c → I y c' → e < ni → e' < ni → act (mk R e) c = act (mk R e') c' → e = e')
    (hk : ∀ H, P H → ∀ e : Fin q → Nat, (∀ i, e i = 0 ∨ ∃ y, cl (H i) = lab y ∧ (A y (H i) ∧ e i < nd ∨ I y (H i) ∧ e i < ni)) →
      P' fun i => act (mk R (e i)) (H i))
    (hb : ∀ n : Fin k → Nat, ∑ y, n y ≤ q → ∏ y, price (fd y) (fi y) nd ni (n y) ≤ b) :
    cnt P ≤ b * cnt P' := by
  -- weight of a chosen set
  let w (y : Fin k) (T : Finset (Fin q)) : ℚ := if T.card = 1 then (if fd y then 1 / (nd : ℚ) else 0) else if T.card = 5 then (if fi y then 1 / (ni : ℚ) ^ 5 else 0) else 0
  let C (y : Fin k) (H : Fin q → Selection) : Finset (Fin q) := univ.filter fun i => cl (H i) = lab y
  let good (y : Fin k) (T : Finset (Fin q)) (H : Fin q → Selection) : Prop :=
    (T.card = 1 ∧ fd y = true ∧ ∀ i ∈ T, A y (H i)) ∨ (T.card = 5 ∧ fi y = true ∧ ∀ i ∈ T, I y (H i))
  have hw : ∀ y T, 0 ≤ w y T := fun y T => by simp only [w]; split_ifs <;> positivity
  -- one choice of sets
  have one : ∀ T : Fin k → Finset (Fin q), cnt (fun H => P H ∧ ∀ y, T y ⊆ C y H ∧ good y (T y) H) ≤
      (∏ y, w y (T y)) * cnt (fun H => P' H ∧ ∀ y, T y ⊆ C y H) := by
    intro T
    by_cases he : ∃ H, P H ∧ ∀ y, T y ⊆ C y H ∧ good y (T y) H
    swap
    · have : cnt (fun H => P H ∧ ∀ y, T y ⊆ C y H ∧ good y (T y) H) = 0 := cnt_zero fun H h => he ⟨H, h⟩
      rw [this]; exact mul_nonneg (prod_nonneg fun y _ => hw _ _) (cnt_nonneg _)
    obtain ⟨H0, -, h0⟩ := he
    have hdis : ∀ y y' i, i ∈ T y → i ∈ T y' → y = y' := fun y y' i h h' => hlab (by
      have a := (h0 y).1 h; have b := (h0 y').1 h'
      simp only [C, mem_filter, mem_univ, true_and] at a b; rw [← a, ← b])
    let n (i : Fin q) : Nat := if h : ∃ y, i ∈ T y then (if (T h.choose).card = 1 then nd else ni) else 1
    have nin : ∀ y i, i ∈ T y → n i = if (T y).card = 1 then nd else ni := fun y i h => by
      have h' : ∃ y, i ∈ T y := ⟨y, h⟩
      simp only [n, dif_pos h', hdis _ _ i h'.choose_spec h]
    have nout : ∀ i, (¬ ∃ y, i ∈ T y) → n i = 1 := fun i h => by simp only [n, dif_neg h]
    have hprod : (∏ y, w y (T y)) * ∏ i, (n i : ℚ) = 1 := by
      have h1 : ∏ i, (n i : ℚ) = ∏ y, ∏ i ∈ T y, (n i : ℚ) := by
        rw [← prod_biUnion fun y _ y' _ hy => disjoint_left.mpr fun i h h' => hy (hdis y y' i h h')]
        refine (prod_subset (subset_univ _) fun i _ hi => ?_).symm
        rw [nout i (fun ⟨y, hy⟩ => hi (mem_biUnion.mpr ⟨y, mem_univ _, hy⟩)), Nat.cast_one]
      rw [h1, ← prod_mul_distrib]
      refine prod_eq_one fun y _ => ?_
      rw [prod_congr rfl fun i hi => by rw [nin y i hi], prod_const]
      have a1 : (nd : ℚ) ≠ 0 := by positivity
      have a2 : (ni : ℚ) ≠ 0 := by positivity
      rcases (h0 y).2 with ⟨h, h', -⟩ | ⟨h, h', -⟩
      · simp [w, h, h', a1]
      · simp [w, h, h', a2]
    have key := shift_le n (fun _ => mk R) (fun H => P H ∧ ∀ y, T y ⊆ C y H ∧ good y (T y) H) (fun H => P' H ∧ ∀ y, T y ⊆ C y H) ?_ ?_
    · calc _ = (∏ y, w y (T y)) * (cnt (fun H => P H ∧ ∀ y, T y ⊆ C y H ∧ good y (T y) H) * ∏ i, (n i : ℚ)) := by
            rw [mul_comm (cnt _), ← mul_assoc, hprod, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left key (prod_nonneg fun y _ => hw _ _)
    · intro H ⟨hH, hT⟩ e he
      have hy : ∀ y, ∀ i ∈ T y, cl (H i) = lab y ∧ (A y (H i) ∧ e i < nd ∨ I y (H i) ∧ e i < ni) := fun y i hi => by
        refine ⟨by simpa [C] using (hT y).1 hi, ?_⟩
        have hn := he i; rw [nin y i hi] at hn
        rcases (hT y).2 with ⟨h, -, h'⟩ | ⟨h, -, h'⟩
        · rw [if_pos h] at hn; exact .inl ⟨h' i hi, hn⟩
        · rw [if_neg (by omega)] at hn; exact .inr ⟨h' i hi, hn⟩
      refine ⟨hk H hH e fun i => ?_, fun y i hi => ?_⟩
      · by_cases hi : ∃ y, i ∈ T y
        · obtain ⟨y, hi⟩ := hi; exact .inr ⟨y, hy y i hi⟩
        · have := he i; rw [nout i hi] at this; exact .inl (by omega)
      · simp only [C, mem_filter, mem_univ, true_and]
        rw [hcl y _ _ (hy y i hi).2]; exact (hy y i hi).1
    · intro H H' ⟨_, hT⟩ ⟨_, hT'⟩ i a b ha hb' heq
      by_cases hi : ∃ y, i ∈ T y
      · obtain ⟨y, hi⟩ := hi
        rw [nin y i hi] at ha hb'
        rcases (hT y).2 with ⟨h, -, h'⟩ | ⟨h, -, h'⟩ <;> rcases (hT' y).2 with ⟨g, -, g'⟩ | ⟨g, -, g'⟩
        · rw [if_pos h] at ha hb'; exact hA y _ _ _ _ (h' i hi) (g' i hi) ha hb' heq
        · omega
        · omega
        · rw [if_neg (by omega)] at ha hb'; exact hI y _ _ _ _ (h' i hi) (g' i hi) ha hb' heq
      · rw [nout i hi] at ha hb'; omega
  -- sum over all choices
  let Ω : Finset (Fin k → Finset (Fin q)) := Fintype.piFinset fun _ => univ
  have cover : cnt P ≤ ∑ T ∈ Ω, cnt (fun H => P H ∧ ∀ y, T y ⊆ C y H ∧ good y (T y) H) := by
      refine cnt_union Ω (fun T H => P H ∧ ∀ y, T y ⊆ C y H ∧ good y (T y) H) fun H hH => ?_
      have : ∀ y, ∃ T : Finset (Fin q), T ⊆ C y H ∧ good y T H := fun y => by
        rcases hP H hH y with ⟨h, i, h1, h2⟩ | ⟨h, h1⟩
        · exact ⟨{i}, by simpa [C] using h1, .inl ⟨card_singleton _, h, by simpa using h2⟩⟩
        · obtain ⟨T, hT, hc⟩ := exists_subset_card_eq h1
          refine ⟨T, fun i hi => ?_, .inr ⟨hc, h, fun i hi => ?_⟩⟩
          · have := hT hi; simp only [mem_filter, mem_univ, true_and] at this; simpa [C] using this.1
          · have := hT hi; simp only [mem_filter, mem_univ, true_and] at this; exact this.2
      choose T hT using this
      exact ⟨T, by simp [Ω], hH, hT⟩
  have swap : ∑ T ∈ Ω, (∏ y, w y (T y)) * cnt (fun H => P' H ∧ ∀ y, T y ⊆ C y H) =
      ∑ H ∈ univ.filter P', ∏ y, ∑ T : Finset (Fin q), (if T ⊆ C y H then w y T else 0) := by
    have h1 : ∀ T : Fin k → Finset (Fin q), (∏ y, w y (T y)) * cnt (fun H => P' H ∧ ∀ y, T y ⊆ C y H) =
        ∑ H ∈ univ.filter P', ∏ y, (if T y ⊆ C y H then w y (T y) else 0) := fun T => by
      rw [cnt_and, mul_sum]
      refine sum_congr rfl fun H _ => ?_
      split_ifs with h
      · rw [mul_one]; exact prod_congr rfl fun y _ => (if_pos (h y)).symm
      · rw [mul_zero]
        push Not at h; obtain ⟨y, hy⟩ := h
        exact (prod_eq_zero (mem_univ y) (if_neg hy)).symm
    rw [sum_congr rfl fun T _ => h1 T, sum_comm]
    exact sum_congr rfl fun H _ => sum_prod_piFinset univ fun y T => if T ⊆ C y H then w y T else 0
  have inner : ∀ y H, ∑ T : Finset (Fin q), (if T ⊆ C y H then w y T else 0) = price (fd y) (fi y) nd ni (C y H).card := fun y H => by
    have h1 : ∀ T : Finset (Fin q), (if T ⊆ C y H then w y T else 0) =
        (if T ∈ powersetCard 1 (C y H) then (if fd y then 1 / (nd : ℚ) else 0) else 0) +
        (if T ∈ powersetCard 5 (C y H) then (if fi y then 1 / (ni : ℚ) ^ 5 else 0) else 0) := fun T => by
      simp only [mem_powersetCard, w]
      by_cases h : T ⊆ C y H
      · by_cases h1 : T.card = 1
        · simp [h, h1]
        · simp [h, h1]
      · simp [h]
    have h2 : ∀ (j : Nat) (x : ℚ), ∑ T : Finset (Fin q), (if T ∈ powersetCard j (C y H) then x else 0) = (C y H).card.choose j * x := fun j x => by
      rw [sum_ite_mem, univ_inter, sum_const, card_powersetCard, nsmul_eq_mul]
    rw [sum_congr rfl fun T _ => h1 T, sum_add_distrib, h2, h2, Nat.choose_one_right]
    unfold price
    congr 1 <;> split_ifs <;> simp [div_eq_mul_inv]
  calc cnt P ≤ _ := cover
    _ ≤ ∑ T ∈ Ω, (∏ y, w y (T y)) * cnt (fun H => P' H ∧ ∀ y, T y ⊆ C y H) := sum_le_sum fun T _ => one T
    _ = _ := swap
    _ ≤ ∑ H ∈ univ.filter P', b := sum_le_sum fun H _ => by
        rw [prod_congr rfl fun y _ => inner y H]
        refine hb _ ?_
        rw [← card_biUnion fun y _ y' _ hy => disjoint_left.mpr fun i h h' => hy (hlab (by
          simp only [C, mem_filter, mem_univ, true_and] at h h'; rw [← h, ← h']))]
        exact (card_le_univ _).trans (by simp)
    _ = b * cnt P' := by rw [sum_const, nsmul_eq_mul, mul_comm]; rfl

/-- For each `y` some signature has `E y`; different `y` need different signatures. -/
theorem slots_le {q k : Nat} (N : Fin k → Nat) (μ : Fin k → Nat → Selection) (E : Fin k → Selection → Prop) (P P' : (Fin q → Selection) → Prop)
    (hP : ∀ H, P H → ∀ y, ∃ i, E y (H i)) (hdis : ∀ y y' c, E y c → E y' c → y = y')
    (hu : ∀ y c c' e e', E y c → E y c' → e < N y → e' < N y → act (μ y e) c = act (μ y e') c' → e = e')
    (hk : ∀ H, P H → ∀ G : Fin q → Selection, (∀ i, G i = H i ∨ ∃ y e, E y (H i) ∧ e < N y ∧ G i = act (μ y e) (H i)) → P' G) :
    cnt P * ∏ y, (N y : ℚ) ≤ q.descFactorial k * cnt P' := by
  have one : ∀ s : Fin k ↪ Fin q, cnt (fun H => P H ∧ ∀ y, E y (H (s y))) * ∏ y, (N y : ℚ) ≤ cnt P' := fun s => by
    let n (i : Fin q) : Nat := if h : ∃ y, s y = i then N h.choose else 1
    let M (i : Fin q) (e : Nat) : Selection := if h : ∃ y, s y = i then μ h.choose e else mk 1 0
    have nin : ∀ y, n (s y) = N y := fun y => by
      have h : ∃ y', s y' = s y := ⟨y, rfl⟩
      simp only [n, dif_pos h, s.injective h.choose_spec]
    have Min : ∀ y e, M (s y) e = μ y e := fun y e => by
      have h : ∃ y', s y' = s y := ⟨y, rfl⟩
      simp only [M, dif_pos h, s.injective h.choose_spec]
    have nout : ∀ i, (¬ ∃ y, s y = i) → n i = 1 := fun i h => by simp only [n, dif_neg h]
    have Mout : ∀ i e, (¬ ∃ y, s y = i) → M i e = mk 1 0 := fun i e h => by simp only [M, dif_neg h]
    have hp : ∏ i, (n i : ℚ) = ∏ y, (N y : ℚ) := by
      rw [← prod_subset (subset_univ (univ.map s)) fun i _ hi => by
        rw [nout i (fun ⟨y, hy⟩ => hi (mem_map.mpr ⟨y, mem_univ _, hy⟩)), Nat.cast_one], prod_map]
      exact prod_congr rfl fun y _ => by rw [nin]
    rw [← hp]
    refine shift_le n M _ _ ?_ ?_
    · rintro H ⟨hH, hE⟩ e he
      refine hk H hH _ fun i => ?_
      by_cases hi : ∃ y, s y = i
      · obtain ⟨y, rfl⟩ := hi
        have := he (s y); rw [nin] at this
        exact .inr ⟨y, e (s y), hE y, this, by rw [Min]⟩
      · exact .inl (by rw [Mout i _ hi, mk_zero])
    · rintro H H' ⟨_, hE⟩ ⟨_, hE'⟩ i a b ha hb heq
      by_cases hi : ∃ y, s y = i
      · obtain ⟨y, rfl⟩ := hi
        rw [nin] at ha hb; rw [Min, Min] at heq
        exact hu y _ _ _ _ (hE y) (hE' y) ha hb heq
      · rw [nout i hi] at ha hb; omega
  obtain ⟨Ω, hΩ, hc⟩ : ∃ Ω : Finset (Fin k ↪ Fin q), (∀ s, s ∈ Ω) ∧ (Ω.card : ℚ) = (q.descFactorial k : ℚ) := by
    refine ⟨univ, fun s => mem_univ s, ?_⟩
    have : (univ : Finset (Fin k ↪ Fin q)).card = q.descFactorial k := by
      rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact congrArg _ this
  have cover : cnt P ≤ ∑ s ∈ Ω, cnt (fun H => P H ∧ ∀ y, E y (H (s y))) := by
    refine cnt_union Ω (fun (s : Fin k ↪ Fin q) H => P H ∧ ∀ y, E y (H (s y))) fun H hH => ?_
    choose f hf using hP H hH
    exact ⟨⟨f, fun y y' h => hdis y y' _ (hf y) (by rw [h]; exact hf y')⟩, hΩ _, hH, hf⟩
  have hN : 0 ≤ ∏ y, (N y : ℚ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
  generalize ∏ y, (N y : ℚ) = Np at one hN ⊢
  generalize q.descFactorial k = dq at hc ⊢
  calc cnt P * Np ≤ (∑ s ∈ Ω, cnt (fun H => P H ∧ ∀ y, E y (H (s y)))) * Np :=
        mul_le_mul_of_nonneg_right cover hN
    _ ≤ ∑ _s ∈ Ω, cnt P' := by rw [sum_mul]; exact sum_le_sum fun s _ => one s
    _ = dq * cnt P' := by rw [sum_const, nsmul_eq_mul, hc]

/-- Share of the lists with property `P`. -/
noncomputable def pb {q : Nat} (P : (Fin q → Selection) → Prop) : ℚ := cnt P / (Fintype.card Selection : ℚ) ^ q

theorem card_pos' : (0 : ℚ) < Fintype.card Selection := by exact_mod_cast Fintype.card_pos
theorem pb_nonneg {q : Nat} (P : (Fin q → Selection) → Prop) : 0 ≤ pb P := div_nonneg (cnt_nonneg _) (by positivity)
theorem pb_of_cnt {q : Nat} {P P' : (Fin q → Selection) → Prop} {b : ℚ} (h : cnt P ≤ b * cnt P') : pb P ≤ b * pb P' := by
  unfold pb; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h (by positivity)
theorem pb_mono {q : Nat} {P P' : (Fin q → Selection) → Prop} (h : ∀ H, P H → P' H) : pb P ≤ pb P' :=
  div_le_div_of_nonneg_right (cnt_mono h) (by positivity)
theorem pb_or {q : Nat} {P P1 P2 : (Fin q → Selection) → Prop} (h : ∀ H, P H → P1 H ∨ P2 H) : pb P ≤ pb P1 + pb P2 := by
  unfold pb; rw [← add_div]; exact div_le_div_of_nonneg_right (cnt_or h) (by positivity)
theorem pb_union {q : Nat} {T : Type*} (Ω : Finset T) {P : (Fin q → Selection) → Prop} (Q : T → (Fin q → Selection) → Prop)
    (h : ∀ H, P H → ∃ x ∈ Ω, Q x H) : pb P ≤ ∑ x ∈ Ω, pb (Q x) := by
  unfold pb; rw [← sum_div]; exact div_le_div_of_nonneg_right (cnt_union Ω Q h) (by positivity)
theorem pb_le_one {q : Nat} (P : (Fin q → Selection) → Prop) : pb P ≤ 1 := by
  unfold pb; rw [div_le_one (pow_pos card_pos' _)]
  have := card_le_univ (univ.filter P); rw [Fintype.card_fun, Fintype.card_fin] at this
  unfold cnt; exact_mod_cast this

/-- Number of signatures with property `G`. -/
noncomputable def gc (G : Selection → Prop) : Nat := (univ.filter G).card

/-- One more signature with property `G`, which at least every `K`-th signature has. -/
theorem fresh_le {q K : Nat} (G : Selection → Prop) (hG : Fintype.card Selection ≤ K * gc G) (P : (Fin q → Selection) → Prop)
    (P' : (Fin (q + 1) → Selection) → Prop) (h : ∀ H f, P H → G f → P' (Fin.cons f H)) : pb P ≤ K * pb P' := by
  have h1 : (univ.filter G).card * (univ.filter P).card ≤ (univ.filter P').card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun x => (Fin.cons x.1 x.2 : Fin (q + 1) → Selection)) ?_ ?_
    · rintro ⟨f, H⟩ hx
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
      exact h H f hx.2 hx.1
    · rintro ⟨f, H⟩ - ⟨f', H'⟩ - heq
      exact Prod.ext (Fin.cons_inj.mp heq).1 (Fin.cons_inj.mp heq).2
  have h2 : cnt P * Fintype.card Selection ≤ K * cnt P' := by
    unfold cnt
    have : (univ.filter P).card * Fintype.card Selection ≤ K * (univ.filter P').card :=
      calc _ ≤ (univ.filter P).card * (K * (univ.filter G).card) := Nat.mul_le_mul_left _ hG
        _ = K * ((univ.filter G).card * (univ.filter P).card) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    exact_mod_cast this
  have c := card_pos'
  unfold pb
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  calc _ = (cnt P * Fintype.card Selection) * (Fintype.card Selection : ℚ) ^ q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

/-- `G` has at least every `card D`-th signature if each signature is determined by a normal form in `G` and a key in `D`. -/
theorem card_fresh {D : Type*} [Fintype D] (N : Nat) (hN : Fintype.card D = N) (G : Selection → Prop) (g : Selection → Selection) (key : Selection → D) (hg : ∀ f, G (g f))
    (hi : ∀ f f', key f = key f' → g f = g f' → f = f') : Fintype.card Selection ≤ N * gc G := by
  unfold gc
  rw [← hN, ← card_univ, ← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun f => (key f, g f)) (fun f _ => by simpa using hg f) fun f _ f' _ h => ?_
  exact hi f f' (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- Product bound: prices below `a y * ρ ^ n`. -/
theorem tan_le {q k : Nat} (f : Fin k → Nat → ℚ) (a : Fin k → ℚ) (ρ : ℚ) (hρ : 1 ≤ ρ) (ha : ∀ y, 0 ≤ a y) (hf0 : ∀ y n, 0 ≤ f y n)
    (hf : ∀ y, ∀ n ≤ q, f y n ≤ a y * ρ ^ n) (n : Fin k → Nat) (hn : ∑ y, n y ≤ q) : ∏ y, f y (n y) ≤ (∏ y, a y) * ρ ^ q := by
  calc ∏ y, f y (n y) ≤ ∏ y, (a y * ρ ^ n y) := prod_le_prod (fun y _ => hf0 _ _) fun y _ =>
        hf y _ ((single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ y)).trans hn)
    _ = (∏ y, a y) * ρ ^ (∑ y, n y) := by rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ hn) (prod_nonneg fun y _ => ha y)

theorem price_nonneg (fd fi : Bool) (nd ni n : Nat) : 0 ≤ price fd fi nd ni n := by unfold price; split_ifs <;> positivity

end ShrincsGolfCandidate.CodeW.Fire

/-! # Firewall: four full groups in one round (`CodeWFireF4.lean`, copy of `S2795/FireF4.lean`)

A group is 8 consecutive owners; it is full if all 8 are known. Four full groups in one round need at least 32 signatures with
given owners: take the last such round. At most three groups are full after it, each with at least 5 opened owners of its own. -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW.Paired (Selection fields leaf_def digit_fix fresh fresh_eq fresh_l fresh_w fresh_u)
open Finset
open scoped Classical

variable {ι : Type*} {U : Nat}

def full (U : Nat) (S : Set Selection) (r g : Nat) : Prop := ∀ x < 8, View.known U S r (8 * g + x)
/-- Full groups of round `r`. -/
noncomputable def fset (U : Nat) (S : Set Selection) (r : Nat) : Finset Nat := (range 64).filter fun g => full U S r g
/-- Some round has four full groups. -/
def F4 (U : Nat) (S : Set Selection) : Prop := ∃ r, 3 ≤ r ∧ r ≤ 14 ∧ 4 ≤ (fset U S r).card

theorem mem_fset {S : Set Selection} {r g : Nat} : g ∈ fset U S r ↔ g < 64 ∧ full U S r g := by unfold fset; rw [mem_filter, mem_range]

/-- An unopened known owner has a full group of children. -/
theorem full_of {S : Set Selection} {r o : Nat} (h : 2 ≤ r) (h' : r < 14) (hk : View.known U S r o) (ho : ¬ View.opened U S r o) : full U S (r + 1) (o % 64) := by
  have := ((known_iff _ h' _).mp hk).resolve_left ho
  rw [roundL_mid h h'] at this
  intro x hx
  have h1 := this x hx
  rwa [show child r o x = 8 * (o % 64) + x by unfold child; rw [roundL_mid h h']; omega] at h1

theorem full_lt {S : Set Selection} {r g g' : Nat} (hF : (fset U S r).card ≤ 3) (T : Finset Nat) (f : Nat → Nat) (hf : Set.InjOn f T)
    (h : ∀ y ∈ T, f y < 64 ∧ full U S r (f y)) : T.card ≤ 3 := by
  refine (card_le_card_of_injOn f (fun y hy => ?_) hf).trans hF
  exact mem_coe.mpr (mem_fset.mpr (h y hy))

/-- A full group has at least 5 opened owners if at most three groups of the next round are full. -/
theorem five_open {S : Set Selection} {r g : Nat} (h : 2 ≤ r) (h' : r ≤ 14) (hg : full U S r g) (hF : r < 14 → (fset U S (r + 1)).card ≤ 3) :
    5 ≤ ((range 8).filter fun x => View.opened U S r (8 * g + x)).card := by
  have hs := card_filter_add_card_filter_not (s := range 8) (fun x => View.opened U S r (8 * g + x))
  rw [card_range] at hs
  have : ((range 8).filter fun x => ¬ View.opened U S r (8 * g + x)).card ≤ 3 := by
    rcases Nat.eq_or_lt_of_le h' with rfl | h3
    · rw [card_eq_zero.mpr]; · omega
      rw [filter_eq_empty_iff]
      intro x hx hn; exact hn (hg x (mem_range.mp hx))
    · refine full_lt (g := 0) (g' := 0) (hF h3) _ (fun x => (8 * g + x) % 64) ?_ ?_
      · intro x hx y hy hxy
        simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx hy hxy
        omega
      · intro x hx
        simp only [mem_filter, mem_range] at hx
        exact ⟨Nat.mod_lt _ (by decide), full_of h h3 (hg x hx.1) hx.2⟩
  omega

theorem xor_cancel {a b o : Nat} (h : a ^^^ o = b ^^^ o) : a = b := by
  have := congrArg (· ^^^ o) h; simpa [Nat.xor_assoc] using this

/-- A shift of the owner of round `R` can be read off if that owner was fixed. -/
theorem read_off {j R o e e' : Nat} {c c' : Selection} (hR : 3 ≤ R) (hR' : R ≤ 14) (he : e < 512) (he' : e' < 512)
    (h : View.owner (2 ^ j) c R = o) (h' : View.owner (2 ^ j) c' R = o) (heq : act (mk R e) c = act (mk R e') c') : e = e' := by
  have h1 : ∀ e < 512, View.owner (2 ^ j) (mk R e) R = e := fun e he => by
    rcases Nat.eq_or_lt_of_le hR with rfl | h3
    · exact (mk_three he).2.2.2
    · exact (mk_hi he h3 hR').2.2.2
  have := congrArg (fun c => View.owner (2 ^ j) c R) heq
  simp only [owner_act _ _ R (by omega), h1 e he, h1 e' he', h, h'] at this
  exact xor_cancel this

/-- Given owners in given rounds, for different signatures. -/
theorem owners_le {q j : Nat} (T : Finset (Nat × Nat)) (hT : ∀ s ∈ T, 3 ≤ s.1 ∧ s.1 ≤ 14) (P : (Fin q → Selection) → Prop)
    (hP : ∀ H, P H → ∀ s ∈ T, ∃ i, View.owner (2 ^ j) (H i) s.1 = s.2)
    (hdis : ∀ s ∈ T, ∀ s' ∈ T, ∀ c, View.owner (2 ^ j) c s.1 = s.2 → View.owner (2 ^ j) c s'.1 = s'.2 → s = s') :
    pb P ≤ q.descFactorial T.card / 512 ^ T.card := by
  let e := T.equivFin
  have h := slots_le (q := q) (k := T.card) (fun _ => 512) (fun y => mk (e.symm y).1.1) (fun y c => View.owner (2 ^ j) c (e.symm y).1.1 = (e.symm y).1.2)
    P (fun _ => True) (fun H hH y => hP H hH _ (e.symm y).2) (fun y y' c h h' => e.symm.injective (Subtype.ext (hdis _ (e.symm y).2 _ (e.symm y').2 c h h')))
    (fun y c c' a b h h' ha hb heq => read_off (hT _ (e.symm y).2).1 (hT _ (e.symm y).2).2 ha hb h h' heq) (fun _ _ _ _ => trivial)
  rw [prod_const, card_univ, Fintype.card_fin] at h
  have h1 := pb_le_one (q := q) (fun _ => True)
  have : pb P ≤ (q.descFactorial T.card / 512 ^ T.card : ℚ) * pb (fun _ : Fin q → Selection => True) := pb_of_cnt (by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact_mod_cast h)
  exact this.trans (mul_le_of_le_one_right (by positivity) h1)

/-- Groups of the next round below the groups in `A`. -/
def cand (A : Finset Nat) : Finset Nat := (A.image (· % 8) ×ˢ range 8).image fun p => 8 * p.1 + p.2
theorem cand_card (A : Finset Nat) (h : A.card = 4) : (cand A).card ≤ 32 :=
  card_image_le.trans (by rw [card_product, card_range]; have := card_image_le (s := A) (f := (· % 8)); omega)
theorem mem_cand {A : Finset Nat} {o : Nat} (h : o / 8 ∈ A) : o % 64 ∈ cand A :=
  mem_image.mpr ⟨(o / 8 % 8, o % 8), mem_product.mpr ⟨mem_image_of_mem _ h, mem_range.mpr (by omega)⟩, by simp only; omega⟩

/-- Owners needed in round `r`, and in the next round for the full groups `G`. -/
def need1 (r : Nat) (A G : Finset Nat) : Finset (Nat × Nat) := ((A ×ˢ range 8).filter fun p => (8 * p.1 + p.2) % 64 ∉ G).image fun p => (r, 8 * p.1 + p.2)
def need2 (r : Nat) (G : Finset Nat) (f : Nat → Finset Nat) : Finset (Nat × Nat) := (G.sigma f).image fun p => (r + 1, 8 * p.1 + p.2)

theorem need_card (r : Nat) (A G : Finset Nat) (f : Nat → Finset Nat) (hA : A.card = 4) (hf : ∀ g ∈ G, (f g).card = 5 ∧ f g ⊆ range 8) :
    32 + G.card ≤ (need1 r A G ∪ need2 r G f).card := by
  have h1 : 32 ≤ (need1 r A G).card + 4 * G.card := by
    unfold need1
    rw [card_image_of_injOn (fun p hp p' hp' h => by
      simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq, Prod.mk.injEq] at hp hp' h
      exact Prod.ext (by omega) (by omega))]
    have := card_filter_add_card_filter_not (s := A ×ˢ range 8) (fun p => (8 * p.1 + p.2) % 64 ∉ G)
    rw [card_product, hA, card_range] at this
    have h2 : ((A ×ˢ range 8).filter fun p => ¬ (8 * p.1 + p.2) % 64 ∉ G).card ≤ (A ×ˢ G).card :=
      card_le_card_of_injOn (fun p => (p.1, (8 * p.1 + p.2) % 64)) (fun p hp => by
        simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq, not_not] at hp
        exact mem_coe.mpr (mem_product.mpr ⟨hp.1.1, hp.2⟩)) fun p hp p' hp' h => by
          simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq, Prod.mk.injEq] at hp hp' h
          obtain ⟨h3, h4⟩ := h
          exact Prod.ext h3 (by rw [h3] at h4; omega)
    rw [card_product, hA] at h2
    omega
  have h2 : (need2 r G f).card = 5 * G.card := by
    unfold need2
    rw [card_image_of_injOn (fun p hp p' hp' h => by
      obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := p'
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, Prod.mk.injEq] at hp hp' h
      have := mem_range.mp ((hf _ hp.1).2 hp.2); have := mem_range.mp ((hf _ hp'.1).2 hp'.2)
      obtain rfl : a = a' := by omega
      obtain rfl : b = b' := by omega
      rfl), card_sigma, sum_congr rfl fun g hg => (hf g hg).1, sum_const, smul_eq_mul, mul_comm]
  have h3 : Disjoint (need1 r A G) (need2 r G f) := disjoint_left.mpr fun s h h' => by
    unfold need1 at h; unfold need2 at h'
    obtain ⟨_, _, rfl⟩ := mem_image.mp h; obtain ⟨_, _, h4⟩ := mem_image.mp h'
    have := congrArg Prod.fst h4; simp only at this; omega
  rw [card_union_of_disjoint h3]; omega

def f4b (q : Nat) : ℚ := 12 * 635376 * (q.descFactorial 32 / 512 ^ 32 + 32 * 56 * q.descFactorial 33 / 512 ^ 33 +
  496 * 56 ^ 2 * q.descFactorial 34 / 512 ^ 34 + 4960 * 56 ^ 3 * q.descFactorial 35 / 512 ^ 35)

theorem f4_witness {S : Set Selection} (h : F4 U S) : ∃ r ∈ Icc 3 14, ∃ A ∈ powersetCard 4 (range 64), ∃ n ∈ range 4, ∃ G ∈ powersetCard n (cand A),
    ∃ f ∈ G.pi fun _ => powersetCard 5 (range 8), (r = 14 → G = ∅) ∧
      ∀ s ∈ need1 r A G ∪ need2 r G (fun g => if hg : g ∈ G then f g hg else ∅), View.opened U S s.1 s.2 := by
  obtain ⟨r0, hr0⟩ := h
  let D := (Icc 3 14).filter fun r => 4 ≤ (fset U S r).card
  have hD : D.Nonempty := ⟨r0, by simp only [D, mem_filter, mem_Icc]; omega⟩
  let r := D.max' hD
  have hr : r ∈ D := D.max'_mem hD
  have hmax : ∀ r', r < r' → r' ≤ 14 → (fset U S r').card ≤ 3 := fun r' h1 h2 => by
    by_contra h3
    have h4 : r' ∈ D := by
      have := (mem_Icc.mp (mem_filter.mp hr).1).1
      simp only [D, mem_filter, mem_Icc]; omega
    exact absurd (D.le_max' r' h4) (by omega)
  obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
  obtain ⟨hr3, hr4⟩ := mem_Icc.mp hr1
  obtain ⟨A, hA, hA4⟩ := exists_subset_card_eq hr2
  have hAf : ∀ g ∈ A, g < 64 ∧ full U S r g := fun g hg => mem_fset.mp (hA hg)
  let G : Finset Nat := if r = 14 then ∅ else (fset U S (r + 1)).filter fun g => g ∈ cand A
  have hG : ∀ g ∈ G, r < 14 ∧ g ∈ fset U S (r + 1) ∧ g ∈ cand A := fun g hg => by
    by_cases h14 : r = 14
    · simp [G, h14] at hg
    · simp only [G, if_neg h14, mem_filter] at hg; exact ⟨by omega, hg⟩
  have hG3 : G.card < 4 := by
    by_cases h14 : r = 14
    · simp [G, h14]
    · have := hmax (r + 1) (by omega) (by omega)
      have : G.card ≤ (fset U S (r + 1)).card := card_le_card fun g hg => (hG g hg).2.1
      omega
  have h5 : ∀ g ∈ G, ∃ t ∈ powersetCard 5 (range 8), ∀ x ∈ t, View.opened U S (r + 1) (8 * g + x) := fun g hg => by
    obtain ⟨h1, h2, _⟩ := hG g hg
    obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (five_open (by omega) (by omega) (mem_fset.mp h2).2 fun h => hmax _ (by omega) (by omega))
    exact ⟨t, mem_powersetCard.mpr ⟨fun x hx => (mem_filter.mp (ht hx)).1, hc⟩, fun x hx => (mem_filter.mp (ht hx)).2⟩
  choose f hf hfo using h5
  refine ⟨r, hr1, A, mem_powersetCard.mpr ⟨fun g hg => mem_range.mpr (hAf g hg).1, hA4⟩, G.card, mem_range.mpr hG3, G,
    mem_powersetCard.mpr ⟨fun g hg => (hG g hg).2.2, rfl⟩, f, mem_pi.mpr hf, fun h => by simp [G, h], fun s hs => ?_⟩
  rcases mem_union.mp hs with hs | hs
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hp3, hp4⟩ := mem_product.mp hp1
    have hk := (hAf _ hp3).2 p.2 (mem_range.mp hp4)
    by_cases h14 : r = 14
    · show View.opened U S r _
      rw [h14] at hk ⊢; exact hk
    · by_contra ho
      refine hp2 ?_
      simp only [G, if_neg h14, mem_filter]
      exact ⟨mem_fset.mpr ⟨Nat.mod_lt _ (by decide), full_of (by omega) (by omega) hk ho⟩,
        mem_cand (by rwa [show (8 * p.1 + p.2) / 8 = p.1 by have := mem_range.mp hp4; omega])⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    obtain ⟨hp1, hp2⟩ := mem_sigma.mp hp
    rw [dif_pos hp1] at hp2
    exact hfo _ hp1 _ hp2

theorem f4_le (j q : Nat) : pb (fun H : Fin q → Selection => F4 (2 ^ j) (Set.range H)) ≤ f4b q := by
  let w (n : Nat) : ℚ := q.descFactorial (32 + n) / 512 ^ (32 + n)
  have one : ∀ r ∈ Icc 3 14, ∀ A ∈ powersetCard 4 (range 64), ∀ n, ∀ G ∈ powersetCard n (cand A), ∀ f ∈ G.pi fun _ => powersetCard 5 (range 8),
      pb (fun H : Fin q → Selection => (r = 14 → G = ∅) ∧ ∀ s ∈ need1 r A G ∪ need2 r G (fun g => if hg : g ∈ G then f g hg else ∅), View.opened (2 ^ j) (Set.range H) s.1 s.2) ≤ w n := by
    intro r hr A hA n G hG f hf
    obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr
    obtain ⟨hG1, rfl⟩ := mem_powersetCard.mp hG
    by_cases hx : r = 14 → G = ∅
    swap
    · have : pb (fun H : Fin q → Selection => (r = 14 → G = ∅) ∧ ∀ s ∈ need1 r A G ∪ need2 r G (fun g => if hg : g ∈ G then f g hg else ∅), View.opened (2 ^ j) (Set.range H) s.1 s.2) = 0 := by
        unfold pb; rw [cnt_zero fun H h => hx h.1, zero_div]
      rw [this]; positivity
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (need_card r A G (fun g => if hg : g ∈ G then f g hg else ∅) (mem_powersetCard.mp hA).2 fun g hg => by
      have := mem_powersetCard.mp (mem_pi.mp hf g hg); simp only [dif_pos hg]; exact ⟨this.2, this.1⟩)
    have hm : ∀ s ∈ T, (s.1 = r ∧ s.2 % 64 ∉ G) ∨ (s.1 = r + 1 ∧ r < 14 ∧ s.2 / 8 ∈ G) := fun s hs => by
      rcases mem_union.mp (hT hs) with h | h
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
        exact .inl ⟨rfl, (mem_filter.mp hp).2⟩
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
        obtain ⟨hp1, hp2⟩ := mem_sigma.mp hp
        rw [dif_pos hp1] at hp2
        have := mem_range.mp ((mem_powersetCard.mp (mem_pi.mp hf _ hp1)).1 hp2)
        refine .inr ⟨rfl, ?_, by simp only; rwa [show (8 * p.1 + p.2) / 8 = p.1 by omega]⟩
        by_contra h14
        rw [hx (by omega)] at hp1; exact absurd hp1 (notMem_empty _)
    have := owners_le (q := q) (j := j) T (fun s hs => by rcases hm s hs with h | h <;> omega)
      (fun H => (r = 14 → G = ∅) ∧ ∀ s ∈ need1 r A G ∪ need2 r G (fun g => if hg : g ∈ G then f g hg else ∅), View.opened (2 ^ j) (Set.range H) s.1 s.2)
      (fun H hH s hs => op_iff.mp (hH.2 s (hT hs))) ?_
    · rwa [hTc] at this
    · intro s hs s' hs' c h1 h2
      have key : ∀ s ∈ T, ∀ s' ∈ T, View.owner (2 ^ j) c s.1 = s.2 → View.owner (2 ^ j) c s'.1 = s'.2 → s.1 = r → s'.1 = r + 1 → False := fun s hs s' hs' h1 h2 h3 h4 => by
        have a := (hm s hs).resolve_right (by omega)
        have b := (hm s' hs').resolve_left (by omega)
        have := (dig3 (2 ^ j) c (r := r) (by omega) b.2.1).1
        rw [← h4, h2, ← h3, h1] at this
        exact a.2 (this ▸ b.2.2)
      rcases hm s hs with a | a <;> rcases hm s' hs' with b | b
      · exact Prod.ext (by omega) (by rw [← h1, ← h2, a.1, b.1])
      · exact (key s hs s' hs' h1 h2 a.1 b.1).elim
      · exact (key s' hs' s hs h2 h1 b.1 a.1).elim
      · exact Prod.ext (by omega) (by rw [← h1, ← h2, a.1, b.1])
  have sum5 : ∀ r ∈ Icc 3 14, ∀ A ∈ powersetCard 4 (range 64),
      pb (fun H : Fin q → Selection => ∃ n ∈ range 4, ∃ G ∈ powersetCard n (cand A), ∃ f ∈ G.pi fun _ => powersetCard 5 (range 8), (r = 14 → G = ∅) ∧
        ∀ s ∈ need1 r A G ∪ need2 r G (fun g => if hg : g ∈ G then f g hg else ∅), View.opened (2 ^ j) (Set.range H) s.1 s.2) ≤
      ∑ n ∈ range 4, ((Nat.choose 32 n : ℚ) * (56 ^ n * w n)) := fun r hr A hA => by
    refine (pb_union (range 4) _ fun H h => h).trans (sum_le_sum fun n _ => ?_)
    refine (pb_union (powersetCard n (cand A)) _ fun H h => h).trans ?_
    have h1 : ∀ G ∈ powersetCard n (cand A), pb (fun H : Fin q → Selection => ∃ f ∈ G.pi fun _ => powersetCard 5 (range 8), (r = 14 → G = ∅) ∧
        ∀ s ∈ need1 r A G ∪ need2 r G (fun g => if hg : g ∈ G then f g hg else ∅), View.opened (2 ^ j) (Set.range H) s.1 s.2) ≤ 56 ^ n * w n := fun G hG => by
      refine (pb_union (G.pi fun _ => powersetCard 5 (range 8)) _ fun H h => h).trans ((sum_le_sum fun f hf => one r hr A hA n G hG f hf).trans ?_)
      rw [sum_const, card_pi, prod_const, card_powersetCard, card_range, (mem_powersetCard.mp hG).2, nsmul_eq_mul]
      exact le_of_eq (by norm_num [Nat.choose])
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_powersetCard, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Nat.choose_le_choose n (cand_card A (mem_powersetCard.mp hA).2)
  refine (pb_union (Icc 3 14) _ fun H h => f4_witness h).trans ?_
  refine (sum_le_sum fun r hr => (pb_union (powersetCard 4 (range 64)) _ fun H h => h).trans (sum_le_sum fun A hA => sum5 r hr A hA)).trans ?_
  rw [sum_const, sum_const, card_powersetCard, card_range, Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul]
  refine le_of_eq ?_
  rw [show Nat.choose 64 4 = 635376 by decide +kernel]
  simp only [sum_range_succ, sum_range_zero, w, f4b, show Nat.choose 32 0 = 1 by rfl, show Nat.choose 32 1 = 32 by decide +kernel,
    show Nat.choose 32 2 = 496 by decide +kernel, show Nat.choose 32 3 = 4960 by decide +kernel]
  push_cast
  ring

end ShrincsGolfCandidate.CodeW.Fire

import ShrincsGolfCandidate.Match.CodeWFireAct

/-! # Firewall: coverage states for a target with zero path (`CodeWFireSt.lean`, copy of `S2795/FireSt.lean`)

A state says, for every round, level and sibling, whether a known child is enough (`pr` false) or a signature must open it. The steps of
the proof go from true to direct coverage, sibling by sibling. Some levels (`ao`) must be met by a signature of the target's own owner.
`Cv.keep`: changing signatures that have no part in the coverage keeps it, up to holes `HL` (levels) and `HS` (siblings). -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW

variable {ι : Type*} {U : Nat} {t : Choice}

/-- Target with owner 0 and leaf 0 in every round. -/
def Zt (t : Choice) : Prop := t.u = 0 ∧ ∀ r, t.lf r = 0

theorem Zt.leaf {t : Choice} (h : Zt t) (r : Nat) : t.leaf r = 0 := by
  unfold Choice.leaf; split_ifs
  · rw [h.2]; rfl
  · rfl

theorem Zt.owner {t : Choice} (h : Zt t) (U : Nat) : ∀ r ≤ 15, owner U t r = 0
  | 0, _ => by rw [owner_zero, h.1]; exact Nat.zero_mod _
  | r + 1, hr => by rw [owner_succ _ _ hr, h.owner U r (by omega), h.leaf]; simp [child]

theorem child0 (r x : Nat) (hx : x < 2 ^ roundL r) : child r 0 x = x := by
  have : 2 ^ roundL r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (roundL_le r).2
  unfold child; rw [Nat.zero_mul, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)

theorem known_last (S : Set Choice) (o : Nat) : known U S 14 o ↔ opened U S 14 o := Iff.rfl
theorem known_iff (S : Set Choice) {r : Nat} (hr : r < 14) (o : Nat) :
    known U S r o ↔ opened U S r o ∨ ∀ x < 2 ^ roundL r, known U S (r + 1) (child r o x) := by
  unfold known
  rw [show 14 - r = (13 - r) + 1 by omega, show 14 - (r + 1) = 13 - r by omega, knownRev, show 13 - (13 - r) = r by omega]

theorem op_iff {H : ι → Choice} {r o : Nat} : opened U (Set.range H) r o ↔ ∃ i, owner U (H i) r = o := by
  unfold opened; constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩; exact ⟨i, h⟩
  · rintro ⟨i, h⟩; exact ⟨_, ⟨i, rfl⟩, h⟩

/-- Level `d` of round `r` is met by a signature of the target's owner. -/
def Amet (U : Nat) (t : Choice) (H : ι → Choice) (r d : Nat) : Prop := ∃ i, owner U (H i) r = 0 ∧ meets r d t (H i)

/-- Leaves below the sibling node of leaf 0 at level `d`. -/
def blk (L d x : Nat) : Prop := agr L d 0 x ∧ ¬ agr L (d + 1) 0 x

open Classical in
def Cv (U : Nat) (t : Choice) (pr ao HL HS : Nat → Nat → Prop) (H : ι → Choice) : Prop :=
  (∀ r < 14, ∀ d < roundL r, HL r d ∨ Amet U t H r d ∨ (¬ ao r d ∧ ∀ x < 2 ^ roundL r, blk (roundL r) d x →
    HS r x ∨ if pr r x then opened U (Set.range H) (r + 1) x else known U (Set.range H) (r + 1) x)) ∧
  ∀ d < 3, ∃ i, owner U (H i) 14 = 0 ∧ (meets 14 d t (H i) ∨ d = 2 ∧ leafSent t (H i))

/-- Changing `c` to `c'` keeps every relevant part: owners in `Rel`, and what `c` does for the target's own owners outside `HL`. -/
structure Kp (U : Nat) (t : Choice) (HL Rel : Nat → Nat → Prop) (c c' : Choice) : Prop where
  rel : ∀ r o, 1 ≤ r → r ≤ 14 → Rel r o → owner U c r = o → owner U c' r = o
  a : ∀ r < 14, ∀ d < roundL r, ¬ HL r d → owner U c r = 0 → meets r d t c → owner U c' r = 0 ∧ meets r d t c'
  a14 : owner U c 14 = 0 → owner U c' 14 = 0
  l14 : c'.leaf 14 = c.leaf 14
  wd : c'.wd = c.wd

theorem Kp.refl (HL Rel : Nat → Nat → Prop) (c : Choice) : Kp U t HL Rel c c :=
  ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h h' => ⟨h, h'⟩, id, rfl, rfl⟩

theorem digit_wd {c c' : Choice} (h : c'.wd = c.wd) (r d : Nat) : c'.digit r d = c.digit r d := by
  unfold Choice.digit Choice.digits; rw [h]

theorem meets_congr {c c' : Choice} {r : Nat} (hl : c'.leaf r = c.leaf r) (h : c'.wd = c.wd) (d : Nat) : meets r d t c' ↔ meets r d t c := by
  unfold meets; rw [hl, digit_wd h]

theorem known_keep {H H' : ι → Choice} {ρ : Nat} {Rel : Nat → Nat → Prop}
    (hk : ∀ i r o, 1 ≤ r → r ≤ 14 → Rel r o → owner U (H i) r = o → owner U (H' i) r = o)
    (hcl : ∀ r, ρ ≤ r → r < 14 → ∀ o, Rel r o → ¬ opened U (Set.range H) r o → known U (Set.range H) r o → ∀ x < 2 ^ roundL r, Rel (r + 1) (child r o x)) :
    ∀ k r o, r + k = 14 → 1 ≤ r → ρ ≤ r → Rel r o → known U (Set.range H) r o → known U (Set.range H') r o := by
  have hop : ∀ r o, 1 ≤ r → r ≤ 14 → Rel r o → opened U (Set.range H) r o → opened U (Set.range H') r o := fun r o h1 h2 h3 h => by
    obtain ⟨i, hi⟩ := op_iff.mp h
    exact op_iff.mpr ⟨i, hk i r o h1 h2 h3 hi⟩
  intro k
  induction k with
  | zero => intro r o hr h1 _ h2 h; obtain rfl : r = 14 := by omega
            exact hop _ _ h1 le_rfl h2 h
  | succ k ih =>
    intro r o hr h1 hρ h2 h
    by_cases ho : opened U (Set.range H) r o
    · exact opened_known (by omega) (hop _ _ h1 (by omega) h2 ho)
    · have hc := hcl r hρ (by omega) o h2 ho h
      rcases (known_iff _ (by omega) _).mp h with h | h
      · exact absurd h ho
      · exact (known_iff _ (by omega) _).mpr (.inr fun x hx => ih _ _ (by omega) (by omega) (by omega) (hc x hx) (h x hx))

theorem Cv.keep (ρ : Nat) {pr ao HL HS Rel : Nat → Nat → Prop} {H H' : ι → Choice} (h : Cv U t pr ao (fun _ _ => False) (fun _ _ => False) H)
    (hk : ∀ i, Kp U t HL Rel (H i) (H' i))
    (hcl : ∀ r, ρ ≤ r → r < 14 → ∀ o, Rel r o → ¬ opened U (Set.range H) r o → known U (Set.range H) r o → ∀ x < 2 ^ roundL r, Rel (r + 1) (child r o x))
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
    unfold leafSent at h2 ⊢
    rwa [(hk i).l14, digit_wd (hk i).wd]

/-- Filling the holes with one more signature `f`. -/
theorem Cv.fill {n : Nat} {pr ao HL HS pr' ao' : Nat → Nat → Prop} {H : Fin n → Choice} {f : Choice} (h : Cv U t pr ao HL HS H)
    (hpr : ∀ r < 14, ∀ d < roundL r, ¬ HL r d → ∀ x < 2 ^ roundL r, pr' r x → pr r x ∨ HS r x)
    (hao : ∀ r d, ao' r d → ao r d ∨ HL r d)
    (hL : ∀ r < 14, ∀ d < roundL r, HL r d → owner U f r = 0 ∧ meets r d t f)
    (hS : ∀ r < 14, ∀ x < 2 ^ roundL r, HS r x → owner U f (r + 1) = x) :
    Cv U t pr' ao' (fun _ _ => False) (fun _ _ => False) (Fin.cons f H : Fin (n + 1) → Choice) := by
  have hsub : Set.range H ⊆ Set.range (Fin.cons f H : Fin (n + 1) → Choice) := by
    rintro _ ⟨i, rfl⟩; exact ⟨i.succ, by simp⟩
  have hopm : ∀ r o, opened U (Set.range H) r o → opened U (Set.range (Fin.cons f H : Fin (n + 1) → Choice)) r o :=
    fun r o ⟨c, hc, e⟩ => ⟨c, hsub hc, e⟩
  refine ⟨fun r hr d hd => .inr ?_, fun d hd => ?_⟩
  · by_cases hl : HL r d
    · exact .inl ⟨0, by simpa using hL r hr d hd hl⟩
    rcases h.1 r hr d hd with h1 | ⟨i, h1⟩ | ⟨h1, h2⟩
    · exact absurd h1 hl
    · exact .inl ⟨i.succ, by simpa using h1⟩
    · refine .inr ⟨fun ha => (hao r d ha).elim h1 hl, fun x hx hb => .inr ?_⟩
      have key : HS r x → opened U (Set.range (Fin.cons f H : Fin (n + 1) → Choice)) (r + 1) x := fun hs =>
        op_iff.mpr ⟨0, by simpa using hS r hr x hx hs⟩
      rcases h2 x hx hb with h3 | h3
      · split_ifs
        · exact key h3
        · exact opened_known (by omega) (key h3)
      · split_ifs with hp'
        · rcases hpr r hr d hd hl x hx hp' with hp | hs
          · rw [if_pos hp] at h3; exact hopm _ _ h3
          · exact key hs
        · split_ifs at h3 with hp
          · exact opened_known (by omega) (hopm _ _ h3)
          · exact knownRev_mono hsub _ _ h3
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
def St (U : Nat) (t : Choice) (c e0 e1 : Nat) (H : ι → Choice) : Prop := Cv U t (pr c) (ao e0 e1) no2 no2 H

end ShrincsGolfCandidate.CodeW.Fire

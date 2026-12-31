import ShrincsGolfCandidate.S2795.FireAct
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Fire
open ShrincsGolfCandidate.S2795
variable {ι : Type*} {U : Nat} {t : Choice}
def Zt (t : Choice) : Prop := t.u = 0 ∧ ∀ r, t.lf r = 0
theorem Zt.leaf {t : Choice} (h : Zt t) (r : Nat) : t.leaf r = 0 := by
  unfold Choice.leaf; split_ifs
  · rw [h.2]; rfl
  · rfl
theorem known_iff (S : Set Choice) {r : Nat} (hr : r < 14) (o : Nat) :
    known U S r o ↔ opened U S r o ∨ ∀ x < 2 ^ roundL r, known U S (r + 1) (child r o x) := by
  unfold known
  rw [show 14 - r = (13 - r) + 1 by omega, show 14 - (r + 1) = 13 - r by omega, knownRev, show 13 - (13 - r) = r by omega]
theorem op_iff {H : ι → Choice} {r o : Nat} : opened U (Set.range H) r o ↔ ∃ i, owner U (H i) r = o := by
  unfold opened; constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩; exact ⟨i, h⟩
  · rintro ⟨i, h⟩; exact ⟨_, ⟨i, rfl⟩, h⟩
def Amet (U : Nat) (t : Choice) (H : ι → Choice) (r d : Nat) : Prop := ∃ i, owner U (H i) r = 0 ∧ meets r d t (H i)
def blk (L d x : Nat) : Prop := agr L d 0 x ∧ ¬ agr L (d + 1) 0 x
open Classical in
def Cv (U : Nat) (t : Choice) (pr ao HL HS : Nat → Nat → Prop) (H : ι → Choice) : Prop :=
  (∀ r < 14, ∀ d < roundL r, HL r d ∨ Amet U t H r d ∨ (¬ ao r d ∧ ∀ x < 2 ^ roundL r, blk (roundL r) d x →
    HS r x ∨ if pr r x then opened U (Set.range H) (r + 1) x else known U (Set.range H) (r + 1) x)) ∧
  ∀ d < 3, ∃ i, owner U (H i) 14 = 0 ∧ (meets 14 d t (H i) ∨ d = 2 ∧ leafSent t (H i))
structure Kp (U : Nat) (t : Choice) (HL Rel : Nat → Nat → Prop) (c c' : Choice) : Prop where
  rel : ∀ r o, 1 ≤ r → r ≤ 14 → Rel r o → owner U c r = o → owner U c' r = o
  a : ∀ r < 14, ∀ d < roundL r, ¬ HL r d → owner U c r = 0 → meets r d t c → owner U c' r = 0 ∧ meets r d t c'
  a14 : owner U c 14 = 0 → owner U c' 14 = 0
  l14 : c'.leaf 14 = c.leaf 14
  wd : c'.wd = c.wd
theorem Kp.refl (HL Rel : Nat → Nat → Prop) (c : Choice) : Kp U t HL Rel c c :=
  ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h h' => ⟨h, h'⟩, id, rfl, rfl⟩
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
def pr (c r x : Nat) : Prop := 16 * r + x < c ∧ ¬ (r = 1 ∧ x = 8)
def ao (e0 e1 r d : Nat) : Prop := r = 0 ∧ d < e0 ∨ r = 1 ∧ d < e1
def no2 : Nat → Nat → Prop := fun _ _ => False
def St (U : Nat) (t : Choice) (c e0 e1 : Nat) (H : ι → Choice) : Prop := Cv U t (pr c) (ao e0 e1) no2 no2 H
end ShrincsGolfCandidate.S2795.Fire

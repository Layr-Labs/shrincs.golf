import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.Ring

/-!
# Tree search: the sort of `ms_twins`, without the machine

Lists of entry numbers, compared by a key. `Runs key w l`: the runs of length `w` of `l` are sorted. A pass of the bottom-up sort turns `Runs key w` into
`Runs key (2 w)`. `tw key l j`: `j` has an equal neighbour in `l`. In a sorted list without repeats that means: another number has the same key (`tw_iff`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

/-- `l` is sorted by `key`. -/
def Srt (key : Nat → Nat) (l : List Nat) : Prop := l.Pairwise fun x y => key x ≤ key y

/-- The merge of the program: the left head, unless the right one is smaller. -/
abbrev mrg (key : Nat → Nat) (l r : List Nat) : List Nat := List.merge l r fun x y => decide (key x ≤ key y)

theorem mrg_nil_left (key : Nat → Nat) (r : List Nat) : mrg key [] r = r := by simp [mrg]
theorem mrg_nil_right (key : Nat → Nat) (l : List Nat) : mrg key l [] = l := by simp [mrg]
theorem mrg_cons (key : Nat → Nat) (x y : Nat) (l r : List Nat) :
    mrg key (x :: l) (y :: r) = if key x ≤ key y then x :: mrg key l (y :: r) else y :: mrg key (x :: l) r := by
  simp [mrg, List.cons_merge_cons]

theorem mrg_perm (key : Nat → Nat) (l r : List Nat) : (mrg key l r).Perm (l ++ r) := List.merge_perm_append _
theorem mrg_length (key : Nat → Nat) (l r : List Nat) : (mrg key l r).length = l.length + r.length := by
  rw [(mrg_perm key l r).length_eq, List.length_append]

theorem mrg_srt {key : Nat → Nat} {l r : List Nat} (hl : Srt key l) (hr : Srt key r) : Srt key (mrg key l r) := by
  have h := List.pairwise_merge (le := fun x y => decide (key x ≤ key y)) (fun a b c => by simp; omega) (fun a b => by simp; omega) l r
    (by simpa [Srt] using hl) (by simpa [Srt] using hr)
  simpa [Srt] using h

/-- Every run of length `w` is sorted. -/
def Runs (key : Nat → Nat) (w : Nat) (l : List Nat) : Prop := ∀ k, Srt key ((l.drop (k * w)).take w)

theorem runs_one (key : Nat → Nat) (l : List Nat) : Runs key 1 l := fun k => by
  rcases h : l.drop (k * 1) with _ | ⟨x, t⟩ <;> simp [Srt]

theorem Runs.srt {key : Nat → Nat} {w : Nat} {l : List Nat} (h : Runs key w l) (hw : l.length ≤ w) : Srt key l := by
  simpa [List.take_of_length_le hw] using h 0

theorem Runs.fst {key : Nat → Nat} {w : Nat} {l : List Nat} (h : Runs key w l) : Srt key (l.take w) := by simpa using h 0
theorem Runs.snd {key : Nat → Nat} {w : Nat} {l : List Nat} (h : Runs key w l) : Srt key ((l.drop w).take w) := by simpa using h 1
theorem Runs.rest {key : Nat → Nat} {w : Nat} {l : List Nat} (h : Runs key w l) : Runs key w (l.drop (2 * w)) := fun k => by
  have := h (k + 2)
  rwa [List.drop_drop, show 2 * w + k * w = (k + 2) * w by ring]

/-- One merged run in front: full, or the last one. -/
theorem Runs.cons {key : Nat → Nat} {w : Nat} {m r : List Nat} (hm : Srt key m) (hr : Runs key w r) (h : m.length = w ∨ m.length ≤ w ∧ r = []) :
    Runs key w (m ++ r) := fun k => by
  rcases h with h | ⟨h, rfl⟩
  · cases k with
    | zero => simpa [← h] using hm
    | succ k =>
      have e : (m ++ r).drop ((k + 1) * w) = r.drop (k * w) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by rw [h, Nat.add_mul]; omega), h, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]; rfl
      rw [e]; exact hr k
  · rw [List.append_nil]
    exact hm.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))

/-! ### Twins -/

/-- `j` has an equal neighbour in `l`. -/
def tw (key : Nat → Nat) : List Nat → Nat → Prop
  | x :: y :: r, j => (key x = key y ∧ (j = x ∨ j = y)) ∨ tw key (y :: r) j
  | _, _ => False

instance decTw (key : Nat → Nat) : ∀ l j, Decidable (tw key l j)
  | [], _ => isFalse id
  | [_], _ => isFalse id
  | x :: y :: r, j => by
      have := decTw key (y :: r) j
      unfold tw; infer_instance

theorem tw_mem {key : Nat → Nat} : ∀ {l : List Nat} {j : Nat}, tw key l j → j ∈ l
  | [], _, h => h.elim
  | [_], _, h => h.elim
  | x :: y :: r, j, h => by
      rcases h with ⟨-, rfl | rfl⟩ | h
      · simp
      · simp
      · exact List.mem_cons_of_mem _ (tw_mem h)

/-- **A mark exactly where a value occurs twice.** -/
theorem tw_iff {key : Nat → Nat} : ∀ {l : List Nat}, Srt key l → l.Nodup → ∀ j, tw key l j ↔ j ∈ l ∧ ∃ i ∈ l, i ≠ j ∧ key i = key j
  | [], _, _, j => by simp [tw]
  | [x], _, _, j => by
      simp only [tw, List.mem_singleton, false_iff]
      rintro ⟨rfl, i, rfl, h, -⟩; exact h rfl
  | x :: y :: r, hs, hn, j => by
      have hs' := List.pairwise_cons.mp hs
      have hn' := List.nodup_cons.mp hn
      have ih := tw_iff hs'.2 hn'.2 j
      have hxy : x ≠ y := fun h => hn'.1 (by simp [h])
      -- an entry with the key of `x` forces `y` to have it too
      have hy : ∀ i ∈ y :: r, key i = key x → key y = key x := fun i hi h => by
        have h1 := hs'.1 y (by simp)
        have h2 : key y ≤ key i := by
          rcases List.mem_cons.mp hi with rfl | hi
          · exact le_rfl
          · exact (List.pairwise_cons.mp hs'.2).1 i hi
        omega
      unfold tw
      constructor
      · rintro (⟨h, rfl | rfl⟩ | h)
        · exact ⟨by simp, y, by simp, hxy.symm, h.symm⟩
        · exact ⟨by simp, x, by simp, hxy, h⟩
        · obtain ⟨h1, i, hi, h2, h3⟩ := ih.mp h
          exact ⟨List.mem_cons_of_mem _ h1, i, List.mem_cons_of_mem _ hi, h2, h3⟩
      · rintro ⟨hj, i, hi, hne, hk⟩
        rcases List.mem_cons.mp hj with rfl | hj2
        · have hi' : i ∈ y :: r := (List.mem_cons.mp hi).resolve_left hne
          exact Or.inl ⟨(hy i hi' hk).symm, Or.inl rfl⟩
        · rcases List.mem_cons.mp hi with rfl | hi
          · by_cases h : j = y
            · exact Or.inl ⟨by rw [hk, h], Or.inr h⟩
            · exact Or.inr (ih.mpr ⟨hj2, y, by simp, fun e => h e.symm, (hy j hj2 hk.symm).trans hk⟩)
          · exact Or.inr (ih.mpr ⟨hj2, i, hi, hne, hk⟩)

/-- Another of the numbers below `n` has the key of `j`. -/
def Dup (key : Nat → Nat) (n j : Nat) : Prop := ∃ i < n, i ≠ j ∧ key i = key j

instance (key : Nat → Nat) (n j : Nat) : Decidable (Dup key n j) := by unfold Dup; infer_instance

theorem tw_iff_dup {key : Nat → Nat} {n : Nat} {l : List Nat} (hp : l.Perm (List.range n)) (hs : Srt key l) (j : Nat) :
    tw key l j ↔ j < n ∧ Dup key n j := by
  rw [tw_iff hs (hp.nodup_iff.mpr List.nodup_range)]
  simp only [hp.mem_iff, List.mem_range, Dup]

/-- The same in the words of `SearchP.loneP`: the value of `j` does not occur exactly once. -/
theorem dup_iff_count {α : Type} [DecidableEq α] {key : Nat → Nat} {vs : List α} (hk : ∀ i (hi : i < vs.length) j (hj : j < vs.length), key i = key j ↔ vs[i] = vs[j])
    {j : Nat} (hj : j < vs.length) : Dup key vs.length j ↔ vs.count vs[j] ≠ 1 := by
  have h1 : 1 ≤ vs.count vs[j] := List.count_pos_iff.mpr (List.getElem_mem hj)
  have h2 : 2 ≤ vs.count vs[j] ↔ Dup key vs.length j := by
    rw [← List.duplicate_iff_two_le_count, List.duplicate_iff_exists_distinct_get]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      simp only [List.get_eq_getElem] at ha hb
      by_cases h : a.1 = j
      · exact ⟨b.1, b.2, fun e => by have : a.1 < b.1 := hab; omega, (hk _ b.2 _ hj).mpr hb.symm⟩
      · exact ⟨a.1, a.2, h, (hk _ a.2 _ hj).mpr ha.symm⟩
    · rintro ⟨i, hi, hne, hkk⟩
      have e := (hk i hi j hj).mp hkk
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact ⟨⟨i, hi⟩, ⟨j, hj⟩, h, e.symm, rfl⟩
      · exact ⟨⟨j, hj⟩, ⟨i, hi⟩, h, rfl, e.symm⟩
  rw [← h2]; omega

/-- Some value occurs twice: the list of values is not `Nodup` (`PSt.twins`). -/
theorem exists_dup_iff {α : Type} [DecidableEq α] {key : Nat → Nat} {vs : List α} (hk : ∀ i (hi : i < vs.length) j (hj : j < vs.length), key i = key j ↔ vs[i] = vs[j]) :
    (∃ j < vs.length, Dup key vs.length j) ↔ ¬ vs.Nodup := by
  constructor
  · rintro ⟨j, hj, i, hi, hne, h⟩ hn
    exact hne ((hn.getElem_inj_iff).mp ((hk i hi j hj).mp h))
  · intro h
    by_contra hc
    apply h
    rw [List.nodup_iff_injective_get]
    intro a b hab
    by_contra hne
    exact hc ⟨b.1, b.2, a.1, a.2, fun e => hne (Fin.ext e), (hk _ a.2 _ b.2).mpr hab⟩

end ShrincsGolfCandidate.S2769.Machine.Sr

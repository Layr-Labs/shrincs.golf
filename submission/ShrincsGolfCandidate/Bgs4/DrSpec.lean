import ShrincsGolfCandidate.Bgs4.SchemeCodec

/-!
# Direct-rank spec facts for the `dr_full` refinement (`DrSpec.lean`)

Pure statements about the iface-v2 decoder (`drScanDigit`, `drUnrankList`, `unrankWotsX`) that
`Machine/DrFull.lean` uses.
-/

namespace ShrincsGolfCandidate.Bgs4.Codebook

open ShrincsGolf ShrincsGolfCandidate.Bgs4

/-- `dr_full`'s `a1`: the position `i` of the first digit `htW l - 2` taken while the step-1 flag `b ≠ 0`
    (positions counted from `i`), else the incoming `a`. -/
def drA1 (l : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, a => a
  | n + 1, s, b, r, i, a =>
      drA1 l n (s - (drScanDigit l n s b (htW l) 0 r).1)
        (if (drScanDigit l n s b (htW l) 0 r).1 = htW l - 2 then b - 1 else b)
        (drScanDigit l n s b (htW l) 0 r).2 (i + 1)
        (if (drScanDigit l n s b (htW l) 0 r).1 = htW l - 2 ∧ b ≠ 0 then i else a)

theorem drScanDigit_spec (l k s b f d r : Nat) (hd : d ≤ s) (hdw : d ≤ htW l - 1) :
    d ≤ (drScanDigit l k s b f d r).1 ∧ (drScanDigit l k s b f d r).1 ≤ s ∧
      (drScanDigit l k s b f d r).1 ≤ htW l - 1 ∧ (drScanDigit l k s b f d r).2 ≤ r := by
  induction f generalizing d r with
  | zero => exact ⟨le_rfl, hd, hdw, le_rfl⟩
  | succ f ih =>
    unfold drScanDigit
    by_cases hstop : d = s ∨ d = htW l - 1
    · rw [if_pos hstop]; exact ⟨le_rfl, hd, hdw, le_rfl⟩
    · rw [if_neg hstop]
      dsimp only
      generalize (if d = htW l - 2 then (if b = 0 then 0 else wotsCnt l k (s - d) (b - 1))
        else wotsCnt l k (s - d) b) = c
      by_cases hlt : r < c
      · rw [if_pos hlt]; exact ⟨le_rfl, hd, hdw, le_rfl⟩
      · rw [if_neg hlt]
        obtain ⟨h1, h2, h3, h4⟩ := ih (d + 1) (r - c) (by omega) (by omega)
        exact ⟨by omega, h2, h3, by omega⟩

theorem drUnrankList_length (l n s b r : Nat) : (drUnrankList l n s b r).length = n := by
  induction n generalizing s b r with
  | zero => rfl
  | succ n ih => simp only [drUnrankList, List.length_cons, ih]

theorem drUnrankList_getD_le (l n s b r j : Nat) : (drUnrankList l n s b r).getD j 0 ≤ htW l - 1 := by
  induction n generalizing s b r j with
  | zero => simp [drUnrankList]
  | succ n ih =>
    cases j with
    | zero =>
      simp only [drUnrankList, List.getD_cons_zero]
      exact (drScanDigit_spec l n s b (htW l) 0 r (Nat.zero_le _) (Nat.zero_le _)).2.2.1
    | succ j =>
      simp only [drUnrankList, List.getD_cons_succ]
      exact ih _ _ _ _

theorem wotsNat_unrankWotsX (l r i : Nat) (hi : i < htL l) :
    wotsNat (unrankWotsX l r) i = (drUnrankList l (htL l) (htV l) 1 r).getD i 0 := by
  have hL := htL_le_24 l
  have hw := htW_le_80 l
  have hle := drUnrankList_getD_le l (htL l) (htV l) 1 r i
  unfold wotsNat unrankWotsX
  rw [dif_pos (by omega)]
  show min ((drUnrankList l (htL l) (htV l) 1 r).getD i 0) 79 = (drUnrankList l (htL l) (htV l) 1 r).getD i 0
  omega

/-- `drA1` is the shifted index of the first entry `htW l - 2` of the unranked list (budget `b = 1`),
    or the incoming `a` (budget `b = 0`, or no such entry). -/
private theorem drA1_eq (l : Nat) : ∀ (n s b r i a : Nat), b ≤ 1 →
    drA1 l n s b r i a = if b = 0 then a else
      (((List.range n).find? (fun ci => (drUnrankList l n s b r).getD ci 0 == htW l - 2)).map
        (· + i)).getD a := by
  intro n
  induction n with
  | zero => intro s b r i a _; simp [drA1]
  | succ n ih =>
    intro s b r i a hb
    have hA : drA1 l (n + 1) s b r i a =
        drA1 l n (s - (drScanDigit l n s b (htW l) 0 r).1)
          (if (drScanDigit l n s b (htW l) 0 r).1 = htW l - 2 then b - 1 else b)
          (drScanDigit l n s b (htW l) 0 r).2 (i + 1)
          (if (drScanDigit l n s b (htW l) 0 r).1 = htW l - 2 ∧ b ≠ 0 then i else a) := rfl
    have hU : drUnrankList l (n + 1) s b r =
        (drScanDigit l n s b (htW l) 0 r).1 :: drUnrankList l n (s - (drScanDigit l n s b (htW l) 0 r).1)
          (if (drScanDigit l n s b (htW l) 0 r).1 = htW l - 2 then b - 1 else b)
          (drScanDigit l n s b (htW l) 0 r).2 := rfl
    rw [hA, hU]
    generalize (drScanDigit l n s b (htW l) 0 r).1 = d
    generalize (drScanDigit l n s b (htW l) 0 r).2 = r'
    rw [ih _ _ _ _ _ (by split_ifs <;> omega)]
    rw [List.range_succ_eq_map, List.find?_cons, List.find?_map]
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have hb1 : b = 1 := by omega
      subst hb1
      by_cases hdβ : d = htW l - 2
      · simp [hdβ]
      · have hne : (d == htW l - 2) = false := by simpa using hdβ
        simp only [hdβ, if_false, one_ne_zero, false_and, List.getD_cons_zero, hne]
        simp only [Function.comp_def, List.getD_cons_succ, Option.map_map]
        congr 2
        funext x
        simp only [Function.comp_apply, Nat.succ_eq_add_one]
        omega

theorem step1Idx_unrankWotsX (l r : Nat) :
    Scheme.step1Idx l (unrankWotsX l r) = drA1 l (htL l) (htV l) 1 r 0 0 := by
  rw [drA1_eq l _ _ _ _ _ _ le_rfl, if_neg one_ne_zero]
  unfold Scheme.step1Idx
  have hcongr : (List.range (htL l)).find? (fun ci => Scheme.htVf (unrankWotsX l r) ci == htW l - 2) =
      (List.range (htL l)).find? (fun ci => (drUnrankList l (htL l) (htV l) 1 r).getD ci 0 == htW l - 2) := by
    apply List.find?_congr
    intro ci hci
    have hci' := List.mem_range.mp hci
    have h := wotsNat_unrankWotsX l r ci hci'
    unfold wotsNat at h
    unfold Scheme.htVf
    rw [h]
  rw [hcongr]
  cases (List.range (htL l)).find? (fun ci => (drUnrankList l (htL l) (htV l) 1 r).getD ci 0 == htW l - 2) <;>
    simp

end ShrincsGolfCandidate.Bgs4.Codebook

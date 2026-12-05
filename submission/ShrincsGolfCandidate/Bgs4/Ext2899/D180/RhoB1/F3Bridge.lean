import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.F2Bridge
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.F3Eval

/-!
# RHO-B1 · Semantic bridge for `F3` (`9L5`, `K = 2300`, 260 slots)
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal
open scoped BigOperators

/-! ### 1. Slot indexing & `f3SpecOf` linearity -/

def f3SubIdx (m v x : Nat) : Nat :=
  match v, x with
  | 1, 0 => m - 1
  | 1, 1 => 10 + (m - 2)
  | 2, 0 => 19 + (m - 2)
  | 1, 2 => 28 + (m - 3)
  | 2, 1 => 36 + (m - 3)
  | _, _ => 44 + (m - 3)

def f3Idx (m v x d : Nat) : Nat := 52 * d + f3SubIdx m v x

def f3BlockSpecOf (g : Nat → Nat → Nat → Int) (j : Nat) : Int :=
  if j < 10 then g (j + 1) 1 0
  else if j < 19 then g (j - 10 + 2) 1 1
  else if j < 28 then g (j - 19 + 2) 2 0
  else if j < 36 then g (j - 28 + 3) 1 2
  else if j < 44 then g (j - 36 + 3) 2 1
  else g (j - 44 + 3) 3 0

def f3SpecOf (g : Nat → Nat → Nat → Fin 5 → Int) (i : Nat) : Int :=
  let d := i / 52
  let j := i % 52
  if hd : d < 5 then f3BlockSpecOf (fun m v x => g m v x ⟨d, hd⟩) j else 0

theorem f3SpecOf_zero (i : Nat) : f3SpecOf (fun _ _ _ _ => 0) i = 0 := by
  unfold f3SpecOf; dsimp only; split_ifs with hd
  · unfold f3BlockSpecOf; split_ifs <;> rfl
  · rfl

theorem f3SpecOf_add (g1 g2 : Nat → Nat → Nat → Fin 5 → Int) (i : Nat) :
    f3SpecOf (fun m v x d => g1 m v x d + g2 m v x d) i = f3SpecOf g1 i + f3SpecOf g2 i := by
  unfold f3SpecOf; dsimp only; split_ifs with hd
  · unfold f3BlockSpecOf; split_ifs <;> rfl
  · simp only [add_zero]

theorem f3SpecOf_sub (g1 g2 : Nat → Nat → Nat → Fin 5 → Int) (i : Nat) :
    f3SpecOf (fun m v x d => g1 m v x d - g2 m v x d) i = f3SpecOf g1 i - f3SpecOf g2 i := by
  unfold f3SpecOf; dsimp only; split_ifs with hd
  · unfold f3BlockSpecOf; split_ifs <;> rfl
  · simp only [sub_zero]

theorem f3SpecOf_neg (g : Nat → Nat → Nat → Fin 5 → Int) (i : Nat) :
    f3SpecOf (fun m v x d => - g m v x d) i = - f3SpecOf g i := by
  unfold f3SpecOf; dsimp only; split_ifs with hd
  · unfold f3BlockSpecOf; split_ifs <;> rfl
  · simp only [neg_zero]

theorem f3SpecOf_smul (c : Int) (g : Nat → Nat → Nat → Fin 5 → Int) (i : Nat) :
    f3SpecOf (fun m v x d => c * g m v x d) i = c * f3SpecOf g i := by
  unfold f3SpecOf; dsimp only; split_ifs with hd
  · unfold f3BlockSpecOf; split_ifs <;> rfl
  · simp only [mul_zero]

theorem f3SpecOf_list_sum {α : Type} (l : List α) (f : α → Nat → Nat → Nat → Fin 5 → Int) (i : Nat) :
    f3SpecOf (fun m v x d => (l.map fun y => f y m v x d).sum) i = (l.map fun y => f3SpecOf (f y) i).sum := by
  unfold f3SpecOf; dsimp only; split_ifs with hd
  · unfold f3BlockSpecOf; split_ifs <;> rfl
  · simp only [List.map_const', List.sum_replicate, nsmul_zero]

theorem f3SubIdx_lt_52 {m v x : Nat} (hm10 : m ≤ 10) (hv1 : 1 ≤ v) (hvx : v + x ≤ 3) :
    f3SubIdx m v x < 52 := by
  have hcases : (v = 1 ∧ x = 0) ∨ (v = 1 ∧ x = 1) ∨ (v = 2 ∧ x = 0) ∨
      (v = 1 ∧ x = 2) ∨ (v = 2 ∧ x = 1) ∨ (v = 3 ∧ x = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [f3SubIdx] <;> omega

theorem f3Idx_lt_260 {m v x d : Nat} (hm10 : m ≤ 10) (hv1 : 1 ≤ v) (hvx : v + x ≤ 3) (hd : d < 5) :
    f3Idx m v x d < 260 := by
  have := f3SubIdx_lt_52 hm10 hv1 hvx
  unfold f3Idx; omega

theorem f3SpecOf_f3Idx (g : Nat → Nat → Nat → Fin 5 → Int) {m v x : Nat} {d : Fin 5}
    (hm10 : m ≤ 10) (hv1 : 1 ≤ v) (hvmx : v + x ≤ m) (hvx : v + x ≤ 3) :
    f3SpecOf g (f3Idx m v x d.val) = g m v x d := by
  have hsub := f3SubIdx_lt_52 hm10 hv1 hvx
  unfold f3SpecOf f3Idx
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hsub, add_zero,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hsub, dif_pos d.isLt]
  have hcases : (v = 1 ∧ x = 0) ∨ (v = 1 ∧ x = 1) ∨ (v = 2 ∧ x = 0) ∨
      (v = 1 ∧ x = 2) ∨ (v = 2 ∧ x = 1) ∨ (v = 3 ∧ x = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [f3SubIdx, f3BlockSpecOf]; rw [if_pos (by omega)]; congr 1; omega
  · simp only [f3SubIdx, f3BlockSpecOf]; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
  · simp only [f3SubIdx, f3BlockSpecOf]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega
  · simp only [f3SubIdx, f3BlockSpecOf]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega
  · simp only [f3SubIdx, f3BlockSpecOf]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega
  · simp only [f3SubIdx, f3BlockSpecOf]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 1; omega

/-! ### 2. `packF3All5` & `PairBound 260` -/

private theorem pack_split52 {A B : Nat} (f : Nat → Nat) :
    pack (A + B) f = pack A f + XB ^ A * pack B (fun i => f (A + i)) := by
  unfold pack
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro i _; rw [pow_add]; ring

private def horner8N (x : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + x * horner8N x k

private theorem horner8N_eq (D : Nat) : ∀ k, horner8N (D * XB) k = hornerSpec (k + 1) D
  | 0 => by simp only [horner8N, hornerSpec, Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
  | k + 1 => by rw [horner8N, horner8N_eq D k, ← hornerSpec_succ]

private theorem horner8_10_eq (D : Nat) :
    horner8_10 (D * XB) = (hornerSpec 8 D, hornerSpec 9 D, hornerSpec 10 D) := by
  have h : horner8_10 (D * XB) = (horner8N (D * XB) 7, horner8N (D * XB) 8, horner8N (D * XB) 9) := rfl
  rw [h, horner8N_eq D 7, horner8N_eq D 8, horner8N_eq D 9]

private def f3BlockLimbFn (pA F D62 j : Nat) : Nat :=
  if j < 10 then pA * D62 ^ j
  else if j < 19 then pA * F * D62 ^ (j - 10)
  else if j < 28 then pA ^ 2 * D62 ^ (j - 19)
  else if j < 36 then pA * F ^ 2 * D62 ^ (j - 28)
  else if j < 44 then pA ^ 2 * F * D62 ^ (j - 36)
  else pA ^ 3 * D62 ^ (j - 44)

private def f3All5LimbFn (pA D : Nat) (F : Nat × Nat × Nat × Nat × Nat) (i : Nat) : Nat :=
  f3BlockLimbFn pA (getF5 (i / 52) F) (D - getF5 (i / 52) F) (i % 52)

section Irred3
attribute [local irreducible] BASE320 XB

private theorem XB8_eq3 : XB8 = XB ^ 8 := by unfold XB8; rfl
private theorem XB9_eq3 : XB9 = XB ^ 9 := by unfold XB9; rfl
private theorem XB10_eq3 : XB10 = XB ^ 10 := by unfold XB10; rfl
private theorem XB52_eq3 : XB52 = XB ^ 52 := by unfold XB52; rfl

private theorem hornerD62_eq (D62 : Nat) :
    hornerD62 D62 = (hornerSpec 8 D62, hornerSpec 9 D62, hornerSpec 10 D62) := by
  unfold hornerD62
  by_cases hD : D62 = 0
  · simp only [hD, beq_self_eq_true, ↓reduceIte]
    rw [hornerSpec_zero 8 (by omega), hornerSpec_zero 9 (by omega), hornerSpec_zero 10 (by omega)]
  · rw [if_neg (by simp only [nat_beq_false hD]; decide)]; exact horner8_10_eq D62

theorem packF3Block_eq (pA F D62 : Nat) :
    packF3Block pA F (hornerD62 D62) = pack 52 (f3BlockLimbFn pA F D62) := by
  rw [hornerD62_eq]
  have hs : ∀ (k : Nat) (f : Nat → Nat), (∀ i < k, f i = D62 ^ i) →
      pack k (fun i => f i) = hornerSpec k D62 := fun k f hf => by
    unfold pack hornerSpec; apply Finset.sum_congr rfl; intro i hi
    dsimp only; rw [hf i (Finset.mem_range.mp hi)]
  have hRHS : pack 52 (f3BlockLimbFn pA F D62) =
      pA * (hornerSpec 10 D62 + XB ^ 10 * (F * hornerSpec 9 D62 + XB ^ 9 * (pA * hornerSpec 9 D62 +
        XB ^ 9 * ((F * F + XB ^ 8 * (pA * (F + XB ^ 8 * pA))) * hornerSpec 8 D62)))) := by
    rw [show (52 : Nat) = 10 + 42 by rfl, pack_split52]
    rw [show (42 : Nat) = 9 + 33 by rfl, pack_split52]
    rw [show (33 : Nat) = 9 + 24 by rfl, pack_split52]
    rw [show (24 : Nat) = 8 + 16 by rfl, pack_split52]
    rw [show (16 : Nat) = 8 + 8 by rfl, pack_split52]
    have c0 : pack 10 (f3BlockLimbFn pA F D62) = pA * hornerSpec 10 D62 := by
      calc pack 10 (f3BlockLimbFn pA F D62) = pA * pack 10 (fun j => D62 ^ j) := by
            rw [pack_smul]; apply pack_congr; intro j hj; simp only [f3BlockLimbFn, hj, ↓reduceIte]
        _ = pA * hornerSpec 10 D62 := by rw [hs 10 _ (fun _ _ => rfl)]
    have c1 : pack 9 (fun j => f3BlockLimbFn pA F D62 (10 + j)) = pA * F * hornerSpec 9 D62 := by
      calc pack 9 (fun j => f3BlockLimbFn pA F D62 (10 + j)) = (pA * F) * pack 9 (fun j => D62 ^ j) := by
            rw [pack_smul]; apply pack_congr; intro j hj
            simp only [f3BlockLimbFn, show ¬ (10 + j < 10) by omega, show 10 + j < 19 by omega, ↓reduceIte,
              Nat.add_sub_cancel_left]
        _ = pA * F * hornerSpec 9 D62 := by rw [hs 9 _ (fun _ _ => rfl)]
    have c2 : pack 9 (fun j => f3BlockLimbFn pA F D62 (10 + (9 + j))) = pA ^ 2 * hornerSpec 9 D62 := by
      calc pack 9 (fun j => f3BlockLimbFn pA F D62 (10 + (9 + j))) = (pA ^ 2) * pack 9 (fun j => D62 ^ j) := by
            rw [pack_smul]; apply pack_congr; intro j hj
            simp only [f3BlockLimbFn, show ¬ (10 + (9 + j) < 10) by omega,
              show ¬ (10 + (9 + j) < 19) by omega, show 10 + (9 + j) < 28 by omega, ↓reduceIte,
              show 10 + (9 + j) - 19 = j by omega]
        _ = pA ^ 2 * hornerSpec 9 D62 := by rw [hs 9 _ (fun _ _ => rfl)]
    have c3 : pack 8 (fun j => f3BlockLimbFn pA F D62 (10 + (9 + (9 + j)))) = pA * F ^ 2 * hornerSpec 8 D62 := by
      calc pack 8 (fun j => f3BlockLimbFn pA F D62 (10 + (9 + (9 + j)))) = (pA * F ^ 2) * pack 8 (fun j => D62 ^ j) := by
            rw [pack_smul]; apply pack_congr; intro j hj
            simp only [f3BlockLimbFn, show ¬ (10 + (9 + (9 + j)) < 10) by omega,
              show ¬ (10 + (9 + (9 + j)) < 19) by omega,
              show ¬ (10 + (9 + (9 + j)) < 28) by omega, show 10 + (9 + (9 + j)) < 36 by omega, ↓reduceIte,
              show 10 + (9 + (9 + j)) - 28 = j by omega]
        _ = pA * F ^ 2 * hornerSpec 8 D62 := by rw [hs 8 _ (fun _ _ => rfl)]
    have c4 : pack 8 (fun j => f3BlockLimbFn pA F D62 (10 + (9 + (9 + (8 + j))))) = pA ^ 2 * F * hornerSpec 8 D62 := by
      calc pack 8 (fun j => f3BlockLimbFn pA F D62 (10 + (9 + (9 + (8 + j))))) = (pA ^ 2 * F) * pack 8 (fun j => D62 ^ j) := by
            rw [pack_smul]; apply pack_congr; intro j hj
            simp only [f3BlockLimbFn, show ¬ (10 + (9 + (9 + (8 + j))) < 10) by omega,
              show ¬ (10 + (9 + (9 + (8 + j))) < 19) by omega,
              show ¬ (10 + (9 + (9 + (8 + j))) < 28) by omega,
              show ¬ (10 + (9 + (9 + (8 + j))) < 36) by omega, show 10 + (9 + (9 + (8 + j))) < 44 by omega, ↓reduceIte,
              show 10 + (9 + (9 + (8 + j))) - 36 = j by omega]
        _ = pA ^ 2 * F * hornerSpec 8 D62 := by rw [hs 8 _ (fun _ _ => rfl)]
    have c5 : pack 8 (fun j => f3BlockLimbFn pA F D62 (10 + (9 + (9 + (8 + (8 + j)))))) = pA ^ 3 * hornerSpec 8 D62 := by
      calc pack 8 (fun j => f3BlockLimbFn pA F D62 (10 + (9 + (9 + (8 + (8 + j)))))) = (pA ^ 3) * pack 8 (fun j => D62 ^ j) := by
            rw [pack_smul]; apply pack_congr; intro j hj
            simp only [f3BlockLimbFn, show ¬ (10 + (9 + (9 + (8 + (8 + j)))) < 10) by omega,
              show ¬ (10 + (9 + (9 + (8 + (8 + j)))) < 19) by omega,
              show ¬ (10 + (9 + (9 + (8 + (8 + j)))) < 28) by omega,
              show ¬ (10 + (9 + (9 + (8 + (8 + j)))) < 36) by omega,
              show ¬ (10 + (9 + (9 + (8 + (8 + j)))) < 44) by omega, ↓reduceIte,
              show 10 + (9 + (9 + (8 + (8 + j)))) - 44 = j by omega]
        _ = pA ^ 3 * hornerSpec 8 D62 := by rw [hs 8 _ (fun _ _ => rfl)]
    rw [c0, c1, c2, c3, c4, c5]; ring
  rw [hRHS]; unfold packF3Block; rw [XB8_eq3, XB9_eq3, XB10_eq3]

theorem packF3All5_eq (pA D : Nat) (F : Nat × Nat × Nat × Nat × Nat) :
    packF3All5 pA F.1 F.2.1 F.2.2.1 F.2.2.2.1 F.2.2.2.2
      (hornerD62 (D - F.1)) (hornerD62 (D - F.2.1)) (hornerD62 (D - F.2.2.1))
      (hornerD62 (D - F.2.2.2.1)) (hornerD62 (D - F.2.2.2.2)) =
    pack 260 (f3All5LimbFn pA D F) := by
  unfold packF3All5
  rw [packF3Block_eq pA F.1 (D - F.1), packF3Block_eq pA F.2.1 (D - F.2.1),
    packF3Block_eq pA F.2.2.1 (D - F.2.2.1), packF3Block_eq pA F.2.2.2.1 (D - F.2.2.2.1),
    packF3Block_eq pA F.2.2.2.2 (D - F.2.2.2.2), XB52_eq3]
  rw [show (260 : Nat) = 52 + 208 by rfl, pack_split52]
  rw [show (208 : Nat) = 52 + 156 by rfl, pack_split52]
  rw [show (156 : Nat) = 52 + 104 by rfl, pack_split52]
  rw [show (104 : Nat) = 52 + 52 by rfl, pack_split52]
  have h0 : pack 52 (f3BlockLimbFn pA F.1 (D - F.1)) = pack 52 (f3All5LimbFn pA D F) := by
    apply pack_congr; intro j hj; unfold f3All5LimbFn
    rw [show j / 52 = 0 by omega, show j % 52 = j by omega]; rfl
  have h1 : pack 52 (f3BlockLimbFn pA F.2.1 (D - F.2.1)) = pack 52 (fun j => f3All5LimbFn pA D F (52 + j)) := by
    apply pack_congr; intro j hj; unfold f3All5LimbFn
    rw [show (52 + j) / 52 = 1 by omega, show (52 + j) % 52 = j by omega]; rfl
  have h2 : pack 52 (f3BlockLimbFn pA F.2.2.1 (D - F.2.2.1)) =
      pack 52 (fun j => f3All5LimbFn pA D F (52 + (52 + j))) := by
    apply pack_congr; intro j hj; unfold f3All5LimbFn
    rw [show (52 + (52 + j)) / 52 = 2 by omega, show (52 + (52 + j)) % 52 = j by omega]; rfl
  have h3 : pack 52 (f3BlockLimbFn pA F.2.2.2.1 (D - F.2.2.2.1)) =
      pack 52 (fun j => f3All5LimbFn pA D F (52 + (52 + (52 + j)))) := by
    apply pack_congr; intro j hj; unfold f3All5LimbFn
    rw [show (52 + (52 + (52 + j))) / 52 = 3 by omega, show (52 + (52 + (52 + j))) % 52 = j by omega]; rfl
  have h4 : pack 52 (f3BlockLimbFn pA F.2.2.2.2 (D - F.2.2.2.2)) =
      pack 52 (fun j => f3All5LimbFn pA D F (52 + (52 + (52 + (52 + j))))) := by
    apply pack_congr; intro j hj; unfold f3All5LimbFn
    rw [show (52 + (52 + (52 + (52 + j)))) / 52 = 4 by omega, show (52 + (52 + (52 + (52 + j)))) % 52 = j by omega]; rfl
  rw [h0, h1, h2, h3, h4]

private theorem pow_triple_le_10 {a b c v x w : Nat} (hvxw : v + x + w ≤ 10) :
    a ^ v * b ^ x * c ^ w ≤ (a + b + c + 1) ^ 10 := by
  have ha : a ≤ a + b + c + 1 := by omega
  have hb : b ≤ a + b + c + 1 := by omega
  have hc : c ≤ a + b + c + 1 := by omega
  calc a ^ v * b ^ x * c ^ w
      ≤ (a + b + c + 1) ^ v * (a + b + c + 1) ^ x * (a + b + c + 1) ^ w :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ha v) (Nat.pow_le_pow_left hb x))
          (Nat.pow_le_pow_left hc w)
    _ = (a + b + c + 1) ^ (v + x + w) := by rw [← Nat.pow_add, ← Nat.pow_add]
    _ ≤ (a + b + c + 1) ^ 10 := Nat.pow_le_pow_right (by omega) hvxw

theorem packF3All5_pairBound (pA D : Nat) (F : Nat × Nat × Nat × Nat × Nat)
    (hFD : ∀ d : Fin 5, getF5 d.val F ≤ D) :
    PairBound 260
      (packF3All5 pA F.1 F.2.1 F.2.2.1 F.2.2.2.1 F.2.2.2.2
        (hornerD62 (D - F.1)) (hornerD62 (D - F.2.1)) (hornerD62 (D - F.2.2.1))
        (hornerD62 (D - F.2.2.2.1)) (hornerD62 (D - F.2.2.2.2)), 0)
      ((pA + D + 1) ^ 10)
      (f3SpecOf (fun m v x d => (pA : Int) ^ v * (getF5 d.val F : Int) ^ x * (D - getF5 d.val F : Int) ^ (m - v - x))) := by
  refine ⟨f3All5LimbFn pA D F, fun _ => 0, packF3All5_eq pA D F, (pack_zero 260).symm, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, Nat.zero_le _⟩
    unfold f3All5LimbFn f3BlockLimbFn
    have hd : i / 52 < 5 := by omega
    have hF_le : getF5 (i / 52) F ≤ D := hFD ⟨i / 52, hd⟩
    have hbound : pA + getF5 (i / 52) F + (D - getF5 (i / 52) F) + 1 = pA + D + 1 := by omega
    rw [← hbound]
    by_cases h1 : i % 52 < 10
    · simp only [h1, ↓reduceIte]; simpa using pow_triple_le_10 (v := 1) (x := 0) (w := i % 52) (by omega)
    · by_cases h2 : i % 52 < 19
      · simp only [h1, h2, ↓reduceIte]; simpa [mul_assoc] using pow_triple_le_10 (v := 1) (x := 1) (w := i % 52 - 10) (by omega)
      · by_cases h3 : i % 52 < 28
        · simp only [h1, h2, h3, ↓reduceIte]; simpa using pow_triple_le_10 (v := 2) (x := 0) (w := i % 52 - 19) (by omega)
        · by_cases h4 : i % 52 < 36
          · simp only [h1, h2, h3, h4, ↓reduceIte]; simpa [mul_assoc] using pow_triple_le_10 (v := 1) (x := 2) (w := i % 52 - 28) (by omega)
          · by_cases h5 : i % 52 < 44
            · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; simpa [mul_assoc] using pow_triple_le_10 (v := 2) (x := 1) (w := i % 52 - 36) (by omega)
            · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; simpa using pow_triple_le_10 (v := 3) (x := 0) (w := i % 52 - 44) (by omega)
  · intro i hi
    have hd : i / 52 < 5 := by omega
    unfold f3All5LimbFn f3BlockLimbFn f3SpecOf f3BlockSpecOf
    rw [dif_pos hd]
    have hF_le : getF5 (i / 52) F ≤ D := hFD ⟨i / 52, hd⟩
    have hcast : ((D - getF5 (i / 52) F : Nat) : Int) = (D : Int) - (getF5 (i / 52) F : Int) := by omega
    by_cases h1 : i % 52 < 10
    · simp only [h1, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, sub_zero, hcast, pow_zero, pow_one, mul_one,
        show i % 52 + 1 - 1 - 0 = i % 52 by omega]
    · by_cases h2 : i % 52 < 19
      · simp only [h1, h2, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, sub_zero, hcast, pow_one,
          show i % 52 - 10 + 2 - 1 - 1 = i % 52 - 10 by omega]
      · by_cases h3 : i % 52 < 28
        · simp only [h1, h2, h3, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, sub_zero, hcast, pow_zero, mul_one,
            show i % 52 - 19 + 2 - 2 - 0 = i % 52 - 19 by omega]
        · by_cases h4 : i % 52 < 36
          · simp only [h1, h2, h3, h4, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, sub_zero, hcast, pow_one,
              show i % 52 - 28 + 3 - 1 - 2 = i % 52 - 28 by omega]
          · by_cases h5 : i % 52 < 44
            · simp only [h1, h2, h3, h4, h5, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, sub_zero, hcast, pow_one,
                show i % 52 - 36 + 3 - 2 - 1 = i % 52 - 36 by omega]
            · simp only [h1, h2, h3, h4, h5, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, sub_zero, hcast, pow_zero, mul_one,
                show i % 52 - 44 + 3 - 3 - 0 = i % 52 - 44 by omega]

end Irred3

/-! ### 3. Semantic `stepF3Spec` and Proof (B) -/

section SpecF3
attribute [local irreducible] keptRanks tbLit pqLit bgsUnrank BASE320 XB

def stepF3Spec (k : Nat) (pA pE : Nat → Bool) (D : Nat) (F : Nat × Nat × Nat × Nat × Nat)
    (m v x : Nat) (d : Fin 5) : Int :=
  if hk : k < 6 then
    let d0 := if k < 5 then wt5 k * keptList.countP pA else 0
    let F0 := if k < 5 then setF5 k (keptList.countP pA) F else F
    let FC := if k < 5 then setF5 k 0 F else F
    stepF3Spec (k + 1) pA pE (D + d0) F0 m v x d -
      ∑ c ∈ Finset.Icc 1 (bgsCap k),
        stepF3Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
          (fun r => pE r && decide (digNat r k = c)) D FC m v x d
  else
    (keptList.countP pE : Int) * (keptList.countP pA : Int) ^ v *
      (getF5 d.val F : Int) ^ x * ((D : Int) - (getF5 d.val F : Int)) ^ (m - v - x)
termination_by 6 - k

private theorem stepF3Spec_6 (pA pE : Nat → Bool) (D : Nat) (F : Nat × Nat × Nat × Nat × Nat)
    (m v x : Nat) (d : Fin 5) :
    stepF3Spec 6 pA pE D F m v x d =
      (keptList.countP pE : Int) * (keptList.countP pA : Int) ^ v *
        (getF5 d.val F : Int) ^ x * ((D : Int) - (getF5 d.val F : Int)) ^ (m - v - x) := by
  rw [stepF3Spec, dif_neg (by omega)]

private theorem stepF3Spec_lt6 {k : Nat} (hk : k < 6) (pA pE : Nat → Bool) (D : Nat)
    (F : Nat × Nat × Nat × Nat × Nat) (m v x : Nat) (d : Fin 5) :
    stepF3Spec k pA pE D F m v x d =
      stepF3Spec (k + 1) pA pE (D + if k < 5 then wt5 k * keptList.countP pA else 0)
        (if k < 5 then setF5 k (keptList.countP pA) F else F) m v x d -
        ∑ c ∈ Finset.Icc 1 (bgsCap k),
          stepF3Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
            (fun r => pE r && decide (digNat r k = c)) D
            (if k < 5 then setF5 k 0 F else F) m v x d := by
  rw [stepF3Spec, dif_pos hk]

private theorem stepF3Spec_zero_left {k : Nat} (hk : k ≤ 6) {pA pE : Nat → Bool}
    (hA : keptList.countP pA = 0) (D : Nat) (F : Nat × Nat × Nat × Nat × Nat) (m v x : Nat) (d : Fin 5)
    (hv : 1 ≤ v) :
    stepF3Spec k pA pE D F m v x d = 0 := by
  induction n : 6 - k generalizing k pA pE D F with
  | zero =>
    have hk6 : k = 6 := by omega
    subst hk6; rw [stepF3Spec_6, hA, Nat.cast_zero, zero_pow (Nat.ne_of_gt hv), mul_zero, zero_mul, zero_mul]
  | succ d' ih =>
    have hk6 : k < 6 := by omega
    rw [stepF3Spec_lt6 hk6]
    have ha0 : ∀ r ∈ keptList, pA r = false := fun r hr => by
      by_contra ht
      have hpos : 0 < keptList.countP pA :=
        List.countP_pos_iff.mpr ⟨r, hr, Bool.eq_true_of_not_eq_false ht⟩
      omega
    have h0 := ih (k := k + 1) (by omega) (pE := pE) hA
      (D + if k < 5 then wt5 k * keptList.countP pA else 0) (if k < 5 then setF5 k (keptList.countP pA) F else F) (by omega)
    have hs : ∑ c ∈ Finset.Icc 1 (bgsCap k),
        stepF3Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
          (fun r => pE r && decide (digNat r k = c)) D
          (if k < 5 then setF5 k 0 F else F) m v x d = 0 := by
      apply Finset.sum_eq_zero; intro c _
      have hc0 : keptList.countP (fun r => pA r && decide (digNat r k < c)) = 0 :=
        List.countP_eq_zero.mpr (fun r hr => by simp only [ha0 r hr, Bool.false_and, Bool.false_eq_true, not_false_eq_true])
      exact ih (k := k + 1) (by omega) (pE := fun r => pE r && decide (digNat r k = c))
        hc0 D (if k < 5 then setF5 k 0 F else F) (by omega)
    rw [h0, hs, sub_zero]

private theorem stepF3Spec_zero_right {k : Nat} (hk : k ≤ 6) {pA pE : Nat → Bool}
    (hE : keptList.countP pE = 0) (D : Nat) (F : Nat × Nat × Nat × Nat × Nat) (m v x : Nat) (d : Fin 5) :
    stepF3Spec k pA pE D F m v x d = 0 := by
  induction n : 6 - k generalizing k pA pE D F with
  | zero =>
    have hk6 : k = 6 := by omega
    subst hk6; rw [stepF3Spec_6, hE, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
  | succ d' ih =>
    have hk6 : k < 6 := by omega
    rw [stepF3Spec_lt6 hk6]
    have he0 : ∀ r ∈ keptList, pE r = false := fun r hr => by
      by_contra ht
      have hpos : 0 < keptList.countP pE :=
        List.countP_pos_iff.mpr ⟨r, hr, Bool.eq_true_of_not_eq_false ht⟩
      omega
    have h0 := ih (k := k + 1) (by omega) (pA := pA) hE
      (D + if k < 5 then wt5 k * keptList.countP pA else 0) (if k < 5 then setF5 k (keptList.countP pA) F else F) (by omega)
    have hs : ∑ c ∈ Finset.Icc 1 (bgsCap k),
        stepF3Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
          (fun r => pE r && decide (digNat r k = c)) D
          (if k < 5 then setF5 k 0 F else F) m v x d = 0 := by
      apply Finset.sum_eq_zero; intro c _
      have hc0 : keptList.countP (fun r => pE r && decide (digNat r k = c)) = 0 :=
        List.countP_eq_zero.mpr (fun r hr => by simp only [he0 r hr, Bool.false_and, Bool.false_eq_true, not_false_eq_true])
      exact ih (k := k + 1) (by omega) (pA := fun r => pA r && decide (digNat r k < c))
        hc0 D (if k < 5 then setF5 k 0 F else F) (by omega)
    rw [h0, hs, sub_zero]

private theorem f3SpecOf_zero_left {k : Nat} (hk : k ≤ 6) {pA pE : Nat → Bool}
    (hA : keptList.countP pA = 0) (D : Nat) (F : Nat × Nat × Nat × Nat × Nat) (i : Nat) :
    f3SpecOf (stepF3Spec k pA pE D F) i = 0 := by
  unfold f3SpecOf; dsimp only; split_ifs with hd
  · unfold f3BlockSpecOf
    by_cases h1 : i % 52 < 10
    · simp only [h1, ↓reduceIte]; exact stepF3Spec_zero_left hk hA D F _ _ _ _ (by omega)
    · by_cases h2 : i % 52 < 19
      · simp only [h1, h2, ↓reduceIte]; exact stepF3Spec_zero_left hk hA D F _ _ _ _ (by omega)
      · by_cases h3 : i % 52 < 28
        · simp only [h1, h2, h3, ↓reduceIte]; exact stepF3Spec_zero_left hk hA D F _ _ _ _ (by omega)
        · by_cases h4 : i % 52 < 36
          · simp only [h1, h2, h3, h4, ↓reduceIte]; exact stepF3Spec_zero_left hk hA D F _ _ _ _ (by omega)
          · by_cases h5 : i % 52 < 44
            · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; exact stepF3Spec_zero_left hk hA D F _ _ _ _ (by omega)
            · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; exact stepF3Spec_zero_left hk hA D F _ _ _ _ (by omega)
  · rfl

private theorem f3SpecOf_zero_right {k : Nat} (hk : k ≤ 6) {pA pE : Nat → Bool}
    (hE : keptList.countP pE = 0) (D : Nat) (F : Nat × Nat × Nat × Nat × Nat) (i : Nat) :
    f3SpecOf (stepF3Spec k pA pE D F) i = 0 := by
  unfold f3SpecOf; dsimp only; split_ifs with hd
  · unfold f3BlockSpecOf
    by_cases h1 : i % 52 < 10
    · simp only [h1, ↓reduceIte]; exact stepF3Spec_zero_right hk hE D F _ _ _ _
    · by_cases h2 : i % 52 < 19
      · simp only [h1, h2, ↓reduceIte]; exact stepF3Spec_zero_right hk hE D F _ _ _ _
      · by_cases h3 : i % 52 < 28
        · simp only [h1, h2, h3, ↓reduceIte]; exact stepF3Spec_zero_right hk hE D F _ _ _ _
        · by_cases h4 : i % 52 < 36
          · simp only [h1, h2, h3, h4, ↓reduceIte]; exact stepF3Spec_zero_right hk hE D F _ _ _ _
          · by_cases h5 : i % 52 < 44
            · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; exact stepF3Spec_zero_right hk hE D F _ _ _ _
            · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; exact stepF3Spec_zero_right hk hE D F _ _ _ _
  · rfl

private def F3_STEP_B : Nat := 2300 * (2300 + 71300 + 1) ^ 10
private def F3_LEAF_B : Nat := 9 * F3_STEP_B

private theorem f3LeafNeg_pairBound (Am Em D : Nat) (F : Nat × Nat × Nat × Nat × Nat)
    (pA pE : Nat → Bool) (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE)
    (hD : D ≤ 71300) (hFD : ∀ d : Fin 5, getF5 d.val F ≤ D) :
    ∀ cnt c acc (Bacc : Nat) (sAcc : Nat → Int),
      1 ≤ c → c + cnt ≤ 9 →
      PairBound 260 (0, acc) Bacc sAcc →
      PairBound 260
        (0, f3LeafNeg Am Em F.1 F.2.1 F.2.2.1 F.2.2.2.1 F.2.2.2.2
          (hornerD62 (D - F.1)) (hornerD62 (D - F.2.1)) (hornerD62 (D - F.2.2.1))
          (hornerD62 (D - F.2.2.2.1)) (hornerD62 (D - F.2.2.2.2)) cnt c acc)
        (Bacc + cnt * F3_STEP_B)
        (fun i => sAcc i - f3SpecOf (fun m v x d => ∑ j ∈ Finset.Ico c (c + cnt),
          stepF3Spec 6 (fun r => pA r && decide (digNat r 5 < j))
            (fun r => pE r && decide (digNat r 5 = j)) D F m v x d) i)
  | 0, c, acc, Bacc, sAcc, _, _, hacc => by
    refine pairBound_congr (pairBound_mono (by simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl) hacc) fun i _ => ?_
    have hz : (fun m v x d => ∑ j ∈ Finset.Ico c (c + 0),
        stepF3Spec 6 (fun r => pA r && decide (digNat r 5 < j))
          (fun r => pE r && decide (digNat r 5 = j)) D F m v x d) = fun _ _ _ _ => 0 := by
      funext m v x d; simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
    rw [hz, f3SpecOf_zero, sub_zero]
  | n + 1, c, acc, Bacc, sAcc, hc1, hcn, hacc => by
    have hc8 : c ≤ bgsCap 5 := by change c ≤ 8; omega
    have hAm5 : Am &&& pqP pqLit 5 c = bitsOf keptList (fun r => pA r && decide (digNat r 5 < c)) := by
      rw [hAm, pqP_pqLit (by omega) hc1 hc8, bitsOf_land]
    have hEm5 : Em &&& pqQ pqLit 5 c = bitsOf keptList (fun r => pE r && decide (digNat r 5 = c)) := by
      rw [hEm, pqQ_pqLit (by omega) hc1 hc8, bitsOf_land]
    have hico : Finset.Ico c (c + (n + 1)) = insert c (Finset.Ico (c + 1) (c + 1 + n)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : c ∉ Finset.Ico (c + 1) (c + 1 + n) := by simp only [Finset.mem_Ico]; omega
    have hsplitSpec : ∀ i, f3SpecOf (fun m v x d => ∑ j ∈ Finset.Ico c (c + (n + 1)),
          stepF3Spec 6 (fun r => pA r && decide (digNat r 5 < j))
            (fun r => pE r && decide (digNat r 5 = j)) D F m v x d) i =
        f3SpecOf (stepF3Spec 6 (fun r => pA r && decide (digNat r 5 < c))
          (fun r => pE r && decide (digNat r 5 = c)) D F) i +
        f3SpecOf (fun m v x d => ∑ j ∈ Finset.Ico (c + 1) (c + 1 + n),
          stepF3Spec 6 (fun r => pA r && decide (digNat r 5 < j))
            (fun r => pE r && decide (digNat r 5 = j)) D F m v x d) i := by
      intro i
      have hfn : (fun m v x d => ∑ j ∈ Finset.Ico c (c + (n + 1)),
            stepF3Spec 6 (fun r => pA r && decide (digNat r 5 < j))
              (fun r => pE r && decide (digNat r 5 = j)) D F m v x d) =
          fun m v x d =>
            stepF3Spec 6 (fun r => pA r && decide (digNat r 5 < c))
              (fun r => pE r && decide (digNat r 5 = c)) D F m v x d +
            ∑ j ∈ Finset.Ico (c + 1) (c + 1 + n),
              stepF3Spec 6 (fun r => pA r && decide (digNat r 5 < j))
                (fun r => pE r && decide (digNat r 5 = j)) D F m v x d := by
        funext m v x d; rw [hico, Finset.sum_insert hnot]
      rw [hfn, f3SpecOf_add]
    rw [f3LeafNeg]; dsimp only
    by_cases hAz : (Am &&& pqP pqLit 5 c) = 0
    · rw [if_pos (beq_iff_eq.mpr hAz)]
      have hA50 : keptList.countP (fun r => pA r && decide (digNat r 5 < c)) = 0 :=
        countP_zero_of_bitsOf_eq_zero (hAm5 ▸ hAz)
      have ih := f3LeafNeg_pairBound Am Em D F pA pE hAm hEm hD hFD n (c + 1) acc Bacc sAcc
        (by omega) (by omega) hacc
      refine pairBound_mono (by ring_nf; omega) (pairBound_congr ih fun i _ => ?_)
      rw [hsplitSpec i, f3SpecOf_zero_left (by omega) hA50 D F i, zero_add]
    · rw [if_neg (by simp only [nat_beq_false hAz]; decide)]
      by_cases hEz : (Em &&& pqQ pqLit 5 c) = 0
      · rw [if_pos (beq_iff_eq.mpr hEz)]
        have hE50 : keptList.countP (fun r => pE r && decide (digNat r 5 = c)) = 0 :=
          countP_zero_of_bitsOf_eq_zero (hEm5 ▸ hEz)
        have ih := f3LeafNeg_pairBound Am Em D F pA pE hAm hEm hD hFD n (c + 1) acc Bacc sAcc
          (by omega) (by omega) hacc
        refine pairBound_mono (by ring_nf; omega) (pairBound_congr ih fun i _ => ?_)
        rw [hsplitSpec i, f3SpecOf_zero_right (by omega) hE50 D F i, zero_add]
      · rw [if_neg (by simp only [nat_beq_false hEz]; decide)]
        have hpopE : pop (Em &&& pqQ pqLit 5 c) =
            keptList.countP (fun r => pE r && decide (digNat r 5 = c)) := by
          rw [hEm]; exact pop_and_Q5 hc1 hc8
        have hpopA : pop (Am &&& pqP pqLit 5 c) =
            keptList.countP (fun r => pA r && decide (digNat r 5 < c)) := by
          rw [hAm]; exact pop_and_P (by omega) hc1 hc8
        let pE5 := pop (Em &&& pqQ pqLit 5 c)
        let pA5 := pop (Am &&& pqP pqLit 5 c)
        have hpE_le : pE5 ≤ 2300 := by dsimp [pE5]; rw [hpopE]; exact le_trans List.countP_le_length (by rw [keptList_length])
        have hpA_le : pA5 ≤ 2300 := by dsimp [pA5]; rw [hpopA]; exact le_trans List.countP_le_length (by rw [keptList_length])
        have hstep := pairBound_swap (pairBound_smul (c := pE5) (packF3All5_pairBound pA5 D F hFD))
        have hBstep : pE5 * (pA5 + D + 1) ^ 10 ≤ F3_STEP_B :=
          Nat.mul_le_mul hpE_le (Nat.pow_le_pow_left (by omega) 10)
        have hstep' : PairBound 260
            (0, pE5 * packF3All5 pA5 F.1 F.2.1 F.2.2.1 F.2.2.2.1 F.2.2.2.2
              (hornerD62 (D - F.1)) (hornerD62 (D - F.2.1)) (hornerD62 (D - F.2.2.1))
              (hornerD62 (D - F.2.2.2.1)) (hornerD62 (D - F.2.2.2.2)))
            F3_STEP_B
            (fun i => - f3SpecOf (stepF3Spec 6 (fun r => pA r && decide (digNat r 5 < c))
              (fun r => pE r && decide (digNat r 5 = c)) D F) i) := by
          refine pairBound_mono hBstep (pairBound_congr hstep fun i _ => ?_)
          change - (((pE5 : Nat) : Int) * f3SpecOf (fun m v x d =>
              (pA5 : Int) ^ v * (getF5 d.val F : Int) ^ x * (D - getF5 d.val F : Int) ^ (m - v - x)) i) = _
          rw [← f3SpecOf_smul]; congr 1; congr 1
          funext m v x d; rw [stepF3Spec_6]; dsimp [pE5, pA5]; rw [hpopE, hpopA]; ring
        have hNextAcc := pairBound_add hacc hstep'
        simp only [pairAdd, add_zero] at hNextAcc
        have ih := f3LeafNeg_pairBound Am Em D F pA pE hAm hEm hD hFD n (c + 1)
          (acc + pE5 * packF3All5 pA5 F.1 F.2.1 F.2.2.1 F.2.2.2.1 F.2.2.2.2
            (hornerD62 (D - F.1)) (hornerD62 (D - F.2.1)) (hornerD62 (D - F.2.2.1))
            (hornerD62 (D - F.2.2.2.1)) (hornerD62 (D - F.2.2.2.2)))
          (Bacc + F3_STEP_B) _ (by omega) (by omega) hNextAcc
        refine pairBound_mono (by ring_nf; omega) (pairBound_congr ih fun i _ => ?_)
        rw [hsplitSpec i]; ring

private theorem f3Leaf_pairBound (Am Em D : Nat) (F : Nat × Nat × Nat × Nat × Nat)
    (pA pE : Nat → Bool) (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE)
    (hD : D ≤ 71300) (hFD : ∀ d : Fin 5, getF5 d.val F ≤ D) :
    PairBound 260 (f3Leaf Am Em D F) F3_LEAF_B (f3SpecOf (stepF3Spec 5 pA pE D F)) := by
  unfold f3Leaf
  by_cases hze : (Am == 0 || Em == 0) = true
  · rw [if_pos hze]
    have hz : keptList.countP pA = 0 ∨ keptList.countP pE = 0 := by
      rcases Bool.or_eq_true _ _ |>.mp hze with h1 | h2
      · left; exact countP_zero_of_bitsOf_eq_zero (hAm ▸ beq_iff_eq.mp h1)
      · right; exact countP_zero_of_bitsOf_eq_zero (hEm ▸ beq_iff_eq.mp h2)
    refine pairBound_mono (Nat.zero_le _) (pairBound_congr (pairBound_zero 260) fun i _ => ?_)
    rcases hz with hA0 | hE0
    · exact (f3SpecOf_zero_left (by omega) hA0 D F i).symm
    · exact (f3SpecOf_zero_right (by omega) hE0 D F i).symm
  · rw [if_neg hze]; dsimp only
    have hpopE : pop Em = keptList.countP pE := by rw [hEm, pop_bitsOf _ _ (by rw [keptList_length]; decide)]
    have hpopA : pop Am = keptList.countP pA := by rw [hAm, pop_bitsOf _ _ (by rw [keptList_length]; decide)]
    have hpE_le : pop Em ≤ 2300 := by rw [hpopE]; exact le_trans List.countP_le_length (by rw [keptList_length])
    have hpA_le : pop Am ≤ 2300 := by rw [hpopA]; exact le_trans List.countP_le_length (by rw [keptList_length])
    have hpos := pairBound_smul (c := pop Em) (packF3All5_pairBound (pop Am) D F hFD)
    have hBpos : pop Em * (pop Am + D + 1) ^ 10 ≤ F3_STEP_B :=
      Nat.mul_le_mul hpE_le (Nat.pow_le_pow_left (by omega) 10)
    have hpos' : PairBound 260
        (pop Em * packF3All5 (pop Am) F.1 F.2.1 F.2.2.1 F.2.2.2.1 F.2.2.2.2
          (hornerD62 (D - F.1)) (hornerD62 (D - F.2.1)) (hornerD62 (D - F.2.2.1))
          (hornerD62 (D - F.2.2.2.1)) (hornerD62 (D - F.2.2.2.2)), 0)
        F3_STEP_B (f3SpecOf (stepF3Spec 6 pA pE D F)) := by
      refine pairBound_mono hBpos (pairBound_congr hpos fun i _ => ?_)
      change ((pop Em : Nat) : Int) * f3SpecOf _ i = _
      rw [← f3SpecOf_smul]; congr 1; funext m v x d
      rw [stepF3Spec_6, hpopE, hpopA]; ring
    have hneg := f3LeafNeg_pairBound Am Em D F pA pE hAm hEm hD hFD 8 1 0 0 (fun _ => 0)
      (by omega) (by omega) (pairBound_zero 260)
    have hadd := pairBound_add hpos' hneg
    simp only [pairAdd, add_zero, zero_add] at hadd
    have hB : F3_STEP_B + (0 + 8 * F3_STEP_B) = F3_LEAF_B := by unfold F3_LEAF_B; ring
    refine pairBound_mono (Nat.le_of_eq hB) (pairBound_congr hadd fun i _ => ?_)
    have hIcc : Finset.Icc 1 (bgsCap 5) = Finset.Ico 1 (1 + 8) := by decide
    rw [zero_sub, ← sub_eq_add_neg, ← f3SpecOf_sub]; congr 1; funext m v x d
    rw [stepF3Spec_lt6 (k := 5) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      add_zero, hIcc]

private theorem getF5_setF5_eq {k j : Nat} (hk : k < 5) (hj : j < 5) (v : Nat) (F : Nat × Nat × Nat × Nat × Nat) :
    getF5 j (setF5 k v F) = if j = k then v else getF5 j F := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem f3Branch_pairBound {k : Nat} (hk : k < 5)
    {next : Nat → Nat → Nat → Nat × Nat × Nat × Nat × Nat → Nat × Nat} {Bnext : Nat}
    (hnext : ∀ Am Em D F pA pE, Am = bitsOf keptList pA → Em = bitsOf keptList pE →
      D ≤ (31 - remWt (k + 1)) * 2300 → (∀ d : Fin 5, getF5 d.val F ≤ D) →
      PairBound 260 (next Am Em D F) Bnext (f3SpecOf (stepF3Spec (k + 1) pA pE D F)))
    (c Am Em D : Nat) (F : Nat × Nat × Nat × Nat × Nat) (hc : c ≤ bgsCap k)
    (pA pE : Nat → Bool) (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE)
    (hD : D ≤ (31 - remWt k) * 2300) (hFD : ∀ d : Fin 5, getF5 d.val F ≤ D) :
    PairBound 260 (f3Branch k next c Am Em D F) Bnext
      (if c == 0 then
        f3SpecOf (stepF3Spec (k + 1) pA pE (D + wt5 k * keptList.countP pA) (setF5 k (keptList.countP pA) F))
      else
        fun i => - f3SpecOf (stepF3Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
          (fun r => pE r && decide (digNat r k = c)) D (setF5 k 0 F)) i) := by
  have hk6 : k < 6 := by omega
  have hrw : remWt k ≤ 31 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hwpos : 1 ≤ wt5 k := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> simp only [wt5] <;> omega
  unfold f3Branch
  by_cases hc0 : c = 0
  · simp only [beq_iff_eq.mpr hc0, ↓reduceIte]
    have hpopA : pop Am = keptList.countP pA := by rw [hAm, pop_bitsOf _ _ (by rw [keptList_length]; decide)]
    have hpA_le : pop Am ≤ 2300 := by rw [hpopA]; exact le_trans List.countP_le_length (by rw [keptList_length])
    have hD' : D + wt5 k * pop Am ≤ (31 - remWt (k + 1)) * 2300 := by
      have hw := remWt_step k hk
      have h1 : wt5 k * pop Am ≤ wt5 k * 2300 := Nat.mul_le_mul_left _ hpA_le
      have hrw2 : remWt (k + 1) ≤ remWt k := by omega
      calc D + wt5 k * pop Am ≤ (31 - remWt k) * 2300 + wt5 k * 2300 := Nat.add_le_add hD h1
        _ = (31 - remWt k + wt5 k) * 2300 := by ring
        _ = (31 - remWt (k + 1)) * 2300 := by congr 1; omega
    have hFD' : ∀ d : Fin 5, getF5 d.val (setF5 k (pop Am) F) ≤ D + wt5 k * pop Am := fun d => by
      rw [getF5_setF5_eq hk d.isLt]; split_ifs with hdk
      · have : pop Am ≤ wt5 k * pop Am := Nat.le_mul_of_pos_left _ hwpos; omega
      · exact le_trans (hFD d) (Nat.le_add_right _ _)
    rw [hpopA]
    exact hnext Am Em (D + wt5 k * keptList.countP pA) (setF5 k (keptList.countP pA) F)
      pA pE hAm hEm (by rw [← hpopA]; exact hD') (by rw [← hpopA]; exact hFD')
  · have hc0b : (c == 0) = false := nat_beq_false hc0
    have hc1 : 1 ≤ c := by omega
    simp only [hc0b, Bool.false_eq_true, ↓reduceIte]
    have hAm1 : Am &&& pqP pqLit k c = bitsOf keptList (fun r => pA r && decide (digNat r k < c)) := by
      rw [hAm, pqP_pqLit hk6 hc1 hc, bitsOf_land]
    have hEm1 : Em &&& pqQ pqLit k c = bitsOf keptList (fun r => pE r && decide (digNat r k = c)) := by
      rw [hEm, pqQ_pqLit hk6 hc1 hc, bitsOf_land]
    have hD' : D ≤ (31 - remWt (k + 1)) * 2300 := by
      have := remWt_step k hk
      exact le_trans hD (Nat.mul_le_mul_right 2300 (by omega))
    have hFD' : ∀ d : Fin 5, getF5 d.val (setF5 k 0 F) ≤ D := fun d => by
      rw [getF5_setF5_eq hk d.isLt]; split_ifs
      · exact Nat.zero_le _
      · exact hFD d
    by_cases hze : (Am &&& pqP pqLit k c == 0 || Em &&& pqQ pqLit k c == 0) = true
    · rw [if_pos hze]
      have hz : keptList.countP (fun r => pA r && decide (digNat r k < c)) = 0 ∨
          keptList.countP (fun r => pE r && decide (digNat r k = c)) = 0 := by
        rcases Bool.or_eq_true _ _ |>.mp hze with h1 | h2
        · left; exact countP_zero_of_bitsOf_eq_zero (hAm1 ▸ beq_iff_eq.mp h1)
        · right; exact countP_zero_of_bitsOf_eq_zero (hEm1 ▸ beq_iff_eq.mp h2)
      refine pairBound_mono (Nat.zero_le _) (pairBound_congr (pairBound_zero 260) fun i _ => ?_)
      rcases hz with hA0 | hE0
      · rw [f3SpecOf_zero_left (by omega) hA0 D _ i, neg_zero]
      · rw [f3SpecOf_zero_right (by omega) hE0 D _ i, neg_zero]
    · rw [if_neg hze]; exact pairBound_swap (hnext _ _ D (setF5 k 0 F) _ _ hAm1 hEm1 hD' hFD')

private theorem foldl_f3Range_pairBound {k : Nat} (hk : k < 5)
    {next : Nat → Nat → Nat → Nat × Nat × Nat × Nat × Nat → Nat × Nat} {Bnext : Nat}
    (hnext : ∀ Am Em D F pA pE, Am = bitsOf keptList pA → Em = bitsOf keptList pE →
      D ≤ (31 - remWt (k + 1)) * 2300 → (∀ d : Fin 5, getF5 d.val F ≤ D) →
      PairBound 260 (next Am Em D F) Bnext (f3SpecOf (stepF3Spec (k + 1) pA pE D F)))
    (Am Em D : Nat) (F : Nat × Nat × Nat × Nat × Nat) (pA pE : Nat → Bool)
    (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE)
    (hD : D ≤ (31 - remWt k) * 2300) (hFD : ∀ d : Fin 5, getF5 d.val F ≤ D) :
    PairBound 260
      ((List.range (bgsCap k + 1)).foldl (fun acc c => pairAdd acc (f3Branch k next c Am Em D F)) (0, 0))
      ((bgsCap k + 1) * Bnext)
      (f3SpecOf (stepF3Spec k pA pE D F)) := by
  have hStep : ∀ c ∈ List.range (bgsCap k + 1),
      PairBound 260 (f3Branch k next c Am Em D F) Bnext _ := fun c hc =>
    f3Branch_pairBound hk hnext c Am Em D F (Nat.lt_succ_iff.mp (List.mem_range.mp hc)) pA pE hAm hEm hD hFD
  have hfold := pairBound_foldl_range (List.range (bgsCap k + 1)) (0, 0) 0 (fun _ => 0)
    (fun c => f3Branch k next c Am Em D F) (fun _ => Bnext) _ (pairBound_zero 260) hStep
  have hB : 0 + ((List.range (bgsCap k + 1)).map fun _ => Bnext).sum = (bgsCap k + 1) * Bnext := by
    rw [zero_add, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  rw [hB] at hfold
  refine pairBound_congr hfold fun i _ => ?_
  have hsum : ∀ (cap : Nat) (f0 : Int) (fc : Nat → Int),
      ((List.range (cap + 1)).map fun c => if c == 0 then f0 else - fc c).sum =
      f0 - ∑ c ∈ Finset.Icc 1 cap, fc c := by
    intro cap f0 fc
    induction cap with
    | zero => simp only [show List.range (0 + 1) = [0] by decide, List.map_singleton,
        beq_self_eq_true, ↓reduceIte, List.sum_singleton, show Finset.Icc 1 0 = ∅ by decide,
        Finset.sum_empty, sub_zero]
    | succ c ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        nat_beq_false (Nat.succ_ne_zero c), Bool.false_eq_true, ↓reduceIte]
      have hico : Finset.Icc 1 (c + 1) = insert (c + 1) (Finset.Icc 1 c) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
  have hk6 : k < 6 := by omega
  have hmap : ((List.range (bgsCap k + 1)).map fun c =>
        (if c == 0 then f3SpecOf (stepF3Spec (k + 1) pA pE (D + wt5 k * keptList.countP pA) (setF5 k (keptList.countP pA) F))
         else fun j => - f3SpecOf (stepF3Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
           (fun r => pE r && decide (digNat r k = c)) D (setF5 k 0 F)) j) i).sum =
      f3SpecOf (fun m v x d => ((List.range (bgsCap k + 1)).map fun c =>
        if c == 0 then stepF3Spec (k + 1) pA pE (D + wt5 k * keptList.countP pA) (setF5 k (keptList.countP pA) F) m v x d
        else - stepF3Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
          (fun r => pE r && decide (digNat r k = c)) D (setF5 k 0 F) m v x d).sum) i := by
    rw [f3SpecOf_list_sum]; congr 1
    apply List.map_congr_left; intro c _
    by_cases h1 : (c == 0) = true
    · simp only [h1, ↓reduceIte]
    · simp only [eq_false h1, Bool.false_eq_true, ↓reduceIte, f3SpecOf_neg]
  rw [zero_add, hmap]; congr 1; funext m v x d
  rw [stepF3Spec_lt6 hk6, if_pos hk, if_pos hk, if_pos hk]
  exact hsum (bgsCap k) _ (fun c => stepF3Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
    (fun r => pE r && decide (digNat r k = c)) D (setF5 k 0 F) m v x d)

private theorem f3Step4_pairBound :
    ∀ Am Em D F pA pE, Am = bitsOf keptList pA → Em = bitsOf keptList pE →
      D ≤ (31 - remWt 4) * 2300 → (∀ d : Fin 5, getF5 d.val F ≤ D) →
      PairBound 260 (f3Step4 Am Em D F) (6 * F3_LEAF_B) (f3SpecOf (stepF3Spec 4 pA pE D F)) := by
  intro Am Em D F pA pE hA hE hD hFD
  change PairBound 260 ((List.range (bgsCap 4 + 1)).foldl _ _) ((bgsCap 4 + 1) * F3_LEAF_B) _
  exact foldl_f3Range_pairBound (k := 4) (by omega) f3Leaf_pairBound Am Em D F pA pE hA hE hD hFD

private theorem f3Step3_pairBound :
    ∀ Am Em D F pA pE, Am = bitsOf keptList pA → Em = bitsOf keptList pE →
      D ≤ (31 - remWt 3) * 2300 → (∀ d : Fin 5, getF5 d.val F ≤ D) →
      PairBound 260 (f3Step3 Am Em D F) (7 * (6 * F3_LEAF_B)) (f3SpecOf (stepF3Spec 3 pA pE D F)) := by
  intro Am Em D F pA pE hA hE hD hFD
  change PairBound 260 ((List.range (bgsCap 3 + 1)).foldl _ _) ((bgsCap 3 + 1) * (6 * F3_LEAF_B)) _
  exact foldl_f3Range_pairBound (k := 3) (by omega) f3Step4_pairBound Am Em D F pA pE hA hE hD hFD

private theorem f3Step2_pairBound :
    ∀ Am Em D F pA pE, Am = bitsOf keptList pA → Em = bitsOf keptList pE →
      D ≤ (31 - remWt 2) * 2300 → (∀ d : Fin 5, getF5 d.val F ≤ D) →
      PairBound 260 (f3Step2 Am Em D F) (8 * (7 * (6 * F3_LEAF_B))) (f3SpecOf (stepF3Spec 2 pA pE D F)) := by
  intro Am Em D F pA pE hA hE hD hFD
  change PairBound 260 ((List.range (bgsCap 2 + 1)).foldl _ _) ((bgsCap 2 + 1) * (7 * (6 * F3_LEAF_B))) _
  exact foldl_f3Range_pairBound (k := 2) (by omega) f3Step3_pairBound Am Em D F pA pE hA hE hD hFD

private theorem f3Step1_pairBound :
    ∀ Am Em D F pA pE, Am = bitsOf keptList pA → Em = bitsOf keptList pE →
      D ≤ (31 - remWt 1) * 2300 → (∀ d : Fin 5, getF5 d.val F ≤ D) →
      PairBound 260 (f3Step1 Am Em D F) (7 * (8 * (7 * (6 * F3_LEAF_B)))) (f3SpecOf (stepF3Spec 1 pA pE D F)) := by
  intro Am Em D F pA pE hA hE hD hFD
  change PairBound 260 ((List.range (bgsCap 1 + 1)).foldl _ _) ((bgsCap 1 + 1) * (8 * (7 * (6 * F3_LEAF_B)))) _
  exact foldl_f3Range_pairBound (k := 1) (by omega) f3Step2_pairBound Am Em D F pA pE hA hE hD hFD

def F3_LIMB_BOUND : Nat := 6 * (7 * (8 * (7 * (6 * F3_LEAF_B))))

theorem F3_LIMB_BOUND_lt_XB : F3_LIMB_BOUND < BASE320 := by
  have h1 : 2300 + 71300 + 1 ≤ 2 ^ 17 := by decide
  have h2 : (2300 + 71300 + 1) ^ 10 ≤ (2 ^ 17) ^ 10 := Nat.pow_le_pow_left h1 10
  have h3 : (2 ^ 17) ^ 10 = 2 ^ 170 := by rw [← Nat.pow_mul]
  have h4 : 6 * (7 * (8 * (7 * (6 * (9 * 2300))))) ≤ 2 ^ 29 := by decide
  have h5 : F3_LIMB_BOUND ≤ 2 ^ 29 * 2 ^ 170 := by
    unfold F3_LIMB_BOUND F3_LEAF_B F3_STEP_B
    calc 6 * (7 * (8 * (7 * (6 * (9 * (2300 * (2300 + 71300 + 1) ^ 10))))))
        = 6 * (7 * (8 * (7 * (6 * (9 * 2300))))) * (2300 + 71300 + 1) ^ 10 := by ring
      _ ≤ 2 ^ 29 * 2 ^ 170 := Nat.mul_le_mul h4 (h3 ▸ h2)
  have h6 : (2 ^ 29 * 2 ^ 170 : Nat) < 2 ^ 320 := by
    rw [← Nat.pow_add]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  exact lt_of_le_of_lt h5 (by unfold BASE320; exact h6)

theorem f3Step0_pairBound :
    PairBound 260 (f3Step0 tbLit.ones tbLit.ones 0 (0, 0, 0, 0, 0)) F3_LIMB_BOUND
      (f3SpecOf (stepF3Spec 0 (fun _ => true) (fun _ => true) 0 (0, 0, 0, 0, 0))) := by
  have hFD0 : ∀ d : Fin 5, getF5 d.val (0, 0, 0, 0, 0) ≤ 0 := fun d => by
    rcases d with ⟨dv, hdv⟩
    rcases (show dv = 0 ∨ dv = 1 ∨ dv = 2 ∨ dv = 3 ∨ dv = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> simp only [getF5, le_rfl]
  change PairBound 260 ((List.range (bgsCap 0 + 1)).foldl _ _) ((bgsCap 0 + 1) * _) _
  exact foldl_f3Range_pairBound (k := 0) (by omega) f3Step1_pairBound
    tbLit.ones tbLit.ones 0 (0, 0, 0, 0, 0) (fun _ => true) (fun _ => true)
    tbLit_valid.1 tbLit_valid.1 (by simp only [remWt, Nat.sub_self, Nat.zero_mul]; exact le_rfl) hFD0

private theorem f3Branch_foldl {α : Type} (l : List α) (k c Am Em D : Nat)
    (F : Nat × Nat × Nat × Nat × Nat)
    (fn : α → Nat → Nat → Nat → Nat × Nat × Nat × Nat × Nat → Nat × Nat) :
    f3Branch k (fun A E D' F' => l.foldl (fun acc x => pairAdd acc (fn x A E D' F')) (0, 0)) c Am Em D F =
      l.foldl (fun acc x => pairAdd acc (f3Branch k (fn x) c Am Em D F)) (0, 0) := by
  unfold f3Branch
  by_cases hc0 : (c == 0) = true
  · simp only [hc0, ↓reduceIte]
  · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
    by_cases hze : (Am &&& pqP pqLit k c == 0 || Em &&& pqQ pqLit k c == 0) = true
    · simp only [hze, ↓reduceIte]; exact (foldl_pairAdd_zero l).symm
    · simp only [hze, Bool.false_eq_true, ↓reduceIte]
      exact pairSwap_foldl_pairAdd l (fun x => fn x (Am &&& pqP pqLit k c) (Em &&& pqQ pqLit k c) D (setF5 k 0 F))

theorem f3Step0_eq_f3EvalList :
    f3Step0 tbLit.ones tbLit.ones 0 (0, 0, 0, 0, 0) = f3EvalList f3Lvl2All := by
  unfold f3Step0 f3EvalList f3Lvl2All
  have h0add : ∀ p : Nat × Nat, pairAdd (0, 0) p = p := fun ⟨a, b⟩ => by
    simp only [pairAdd, Nat.zero_add]
  have hf1 : ∀ (l0 : List Nat),
      l0.foldl (fun acc c0 => pairAdd acc (f3Branch 0 f3Step1 c0 tbLit.ones tbLit.ones 0 (0, 0, 0, 0, 0))) (0, 0) =
      (l0.flatMap fun c0 => (List.range 7).map fun c1 => (c0, c1)).foldl
        (fun acc item => pairAdd acc (f3EvalLvl2 item)) (0, 0) := by
    intro l0
    induction l0 with
    | nil => rfl
    | cons c0 t ih =>
      simp only [List.flatMap_cons, List.foldl_cons, foldl_pairAdd_append]
      rw [foldl_pairAdd_init t _ (pairAdd (0, 0) _), h0add, ih]
      congr 1
      have hs1 : f3Step1 = fun A E D F => (List.range 7).foldl
          (fun acc c => pairAdd acc (f3Branch 1 f3Step2 c A E D F)) (0, 0) := by
        funext A E D F; unfold f3Step1; rfl
      rw [hs1, f3Branch_foldl (List.range 7) 0 c0 tbLit.ones tbLit.ones 0 (0, 0, 0, 0, 0)
        (fun c1 => f3Branch 1 f3Step2 c1), List.foldl_map]
      rfl
  exact hf1 (List.range 6)

/-! ### 4. Proof (A): `stepF3Spec 0 ... = ieF3Sum m v x d` -/

private theorem stepF3Spec_eq_tailSum {k : Nat} (hk : k ≤ 6)
    (S : Finset (Fin 6)) (hS : ∀ i ∈ S, i.val < k)
    (thresh : Fin 6 → Nat)
    (pA pE : Nat → Bool)
    (hpA : ∀ r ∈ keptList, pA r = decide (∀ i ∈ S, digNat r i.val < thresh i))
    (D : Nat) (F : Nat × Nat × Nat × Nat × Nat)
    (m v x : Nat) (d : Fin 5) (hv : 1 ≤ v)
    (hD : D = ∑ j : Fin 5, if j.val < k ∧ ⟨j.val, by omega⟩ ∉ S then
      wt j * A_vec thresh (S.filter (·.val < j.val)) else 0)
    (hF : ∀ j : Fin 5, j.val < k → getF5 j.val F =
      if ⟨j.val, by omega⟩ ∈ S then 0 else A_vec thresh (S.filter (·.val < j.val))) :
    (-1 : Int) ^ S.card * stepF3Spec k pA pE D F m v x d =
      ∑ r ∈ keptRanks,
        if pE r.val = true then
          extendSum k S (fun T =>
            (-1 : Int) ^ T.card *
              (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) ^ v *
              (if ⟨d.val, by omega⟩ ∈ T then (0 : Int)
               else (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (T.filter (·.val < d.val)) : Int)) ^ x *
              ((D_vec (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) -
               (if ⟨d.val, by omega⟩ ∈ T then (0 : Int)
                else (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (T.filter (·.val < d.val)) : Int))) ^ (m - v - x))
        else 0 := by
  induction n : 6 - k generalizing k S thresh pA pE D F with
  | zero =>
    have hk6 : k = 6 := by omega
    subst hk6
    rw [stepF3Spec_6]
    have hA : keptList.countP pA = A_vec thresh S := by
      have := A_vec_patch_of_sub (k := 6) (S := S) (T := S)
        (by ext i; simp only [Finset.mem_filter]; exact ⟨And.left, fun hi => ⟨hi, i.isLt⟩⟩)
        hpA (fun i _ => i.isLt) thresh
      have hp6 : patch 6 thresh thresh = thresh := by funext i; simp only [patch, i.isLt, ↓reduceIte]
      rw [hp6] at this; exact this.symm
    have hD6 : D = D_vec thresh S := by
      rw [hD]; unfold D_vec; apply Finset.sum_congr rfl; intro j _
      by_cases hj : ⟨j.val, by omega⟩ ∈ S
      · simp only [show j.val < 6 by omega, hj, not_true_eq_false, and_false, ↓reduceIte]
      · simp only [show j.val < 6 by omega, hj, not_false_eq_true, and_true, ↓reduceIte]
    have hFd : (getF5 d.val F : Int) =
        if ⟨d.val, by omega⟩ ∈ S then 0 else (A_vec thresh (S.filter (·.val < d.val)) : Int) := by
      rw [hF d (by omega)]; split_ifs <;> rfl
    have hE : (∑ r ∈ keptRanks, if pE r.val = true then (1 : Int) else 0) = (keptList.countP pE : Int) :=
      sum_keptRanks_ite pE
    have hC : (-1 : Int) ^ S.card * ((keptList.countP pE : Int) * (keptList.countP pA : Int) ^ v *
          (getF5 d.val F : Int) ^ x * ((D : Int) - (getF5 d.val F : Int)) ^ (m - v - x)) =
        (∑ r ∈ keptRanks, if pE r.val = true then (1 : Int) else 0) *
          ((-1 : Int) ^ S.card * (A_vec thresh S : Int) ^ v *
            (if ⟨d.val, by omega⟩ ∈ S then (0 : Int) else (A_vec thresh (S.filter (·.val < d.val)) : Int)) ^ x *
            ((D_vec thresh S : Int) -
              (if ⟨d.val, by omega⟩ ∈ S then (0 : Int) else (A_vec thresh (S.filter (·.val < d.val)) : Int))) ^ (m - v - x)) := by
      rw [hE, hA, hD6, hFd]; ring
    rw [hC, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _
    by_cases h : pE r.val = true
    · simp only [h, ↓reduceIte, one_mul, extendSum_6]
      have hp : patch 6 thresh (fun i => (bgsUnrank r i).val) = thresh := by
        funext i; simp only [patch, i.isLt, ↓reduceIte]
      rw [hp]
    · rw [if_neg h, if_neg h, zero_mul]
  | succ rem ih =>
    have hk6 : k < 6 := by omega
    rw [stepF3Spec_lt6 hk6]
    let ik : Fin 6 := ⟨k, hk6⟩
    have hik_not : ik ∉ S := fun hin => by have := hS ik hin; simp only [ik] at this; omega
    have hsplit_rhs :
        (∑ r ∈ keptRanks, if pE r.val = true then
          extendSum k S (fun T => (-1 : Int) ^ T.card *
            (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) ^ v *
            (if ⟨d.val, by omega⟩ ∈ T then (0 : Int)
             else (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (T.filter (·.val < d.val)) : Int)) ^ x *
            ((D_vec (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) -
             (if ⟨d.val, by omega⟩ ∈ T then (0 : Int)
              else (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (T.filter (·.val < d.val)) : Int))) ^ (m - v - x)) else 0) =
        (∑ r ∈ keptRanks, if pE r.val = true then
          extendSum (k + 1) S (fun T => (-1 : Int) ^ T.card *
            (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) ^ v *
            (if ⟨d.val, by omega⟩ ∈ T then (0 : Int)
             else (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (T.filter (·.val < d.val)) : Int)) ^ x *
            ((D_vec (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) -
             (if ⟨d.val, by omega⟩ ∈ T then (0 : Int)
              else (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (T.filter (·.val < d.val)) : Int))) ^ (m - v - x)) else 0) +
        (∑ r ∈ keptRanks, if pE r.val = true then
          extendSum (k + 1) (insert ik S) (fun T => (-1 : Int) ^ T.card *
            (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) ^ v *
            (if ⟨d.val, by omega⟩ ∈ T then (0 : Int)
             else (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (T.filter (·.val < d.val)) : Int)) ^ x *
            ((D_vec (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) -
             (if ⟨d.val, by omega⟩ ∈ T then (0 : Int)
              else (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (T.filter (·.val < d.val)) : Int))) ^ (m - v - x)) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _
      by_cases hE : pE r.val = true
      · rw [if_pos hE, if_pos hE, if_pos hE, extendSum_lt6 hk6]
      · rw [if_neg hE, if_neg hE, if_neg hE, zero_add]
    rw [hsplit_rhs, mul_sub, sub_eq_add_neg]
    congr 1
    · -- Branch 1: k ∉ T
      have hA_eq : A_vec thresh S = keptList.countP pA := by
        have := A_vec_patch_of_sub (k := k) (S := S) (T := S)
          (by ext i; simp only [Finset.mem_filter]; exact ⟨And.left, fun hi => ⟨hi, hS i hi⟩⟩) hpA hS thresh
        have hpat : A_vec (patch k thresh thresh) S = A_vec thresh S := by
          unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply and_congr_right; intro _
          constructor <;> intro h i hi <;> have h1 := h i hi <;> simpa only [patch, hS i hi, ↓reduceIte] using h1
        rw [hpat] at this; exact this
      have hD' : (D + if k < 5 then wt5 k * keptList.countP pA else 0) =
          ∑ j : Fin 5, if j.val < k + 1 ∧ ⟨j.val, by omega⟩ ∉ S then
            wt j * A_vec thresh (S.filter (·.val < j.val)) else 0 := by
        rw [hD]
        by_cases hk5 : k < 5
        · rw [if_pos hk5]
          let jk : Fin 5 := ⟨k, hk5⟩
          have hSfil : S.filter (·.val < k) = S := by
            ext i; simp only [Finset.mem_filter]; exact ⟨And.left, fun hi => ⟨hi, hS i hi⟩⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jk),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jk)]
          have hjkL : (if jk.val < k ∧ ⟨jk.val, by omega⟩ ∉ S then wt jk * A_vec thresh (S.filter (·.val < jk.val)) else 0) = 0 := by
            simp only [jk, Nat.lt_irrefl, false_and, ↓reduceIte]
          have hjk_not : (⟨jk.val, by omega⟩ : Fin 6) ∉ S := hik_not
          have hjkR : (if jk.val < k + 1 ∧ ⟨jk.val, by omega⟩ ∉ S then wt jk * A_vec thresh (S.filter (·.val < jk.val)) else 0) =
              wt5 k * keptList.countP pA := by
            simp only [jk, Nat.lt_succ_self, true_and, hjk_not, not_false_eq_true, ↓reduceIte, hSfil, hA_eq]
            congr 1; rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
          have hrest : ∑ j ∈ Finset.univ.erase jk,
              (if j.val < k ∧ ⟨j.val, by omega⟩ ∉ S then wt j * A_vec thresh (S.filter (·.val < j.val)) else 0) =
            ∑ j ∈ Finset.univ.erase jk,
              (if j.val < k + 1 ∧ ⟨j.val, by omega⟩ ∉ S then wt j * A_vec thresh (S.filter (·.val < j.val)) else 0) := by
            apply Finset.sum_congr rfl; intro j hj
            have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            by_cases hjk : j.val < k
            · simp only [hjk, show j.val < k + 1 by omega]
            · simp only [hjk, show ¬ (j.val < k + 1) by omega, false_and, ↓reduceIte]
          rw [hjkL, hjkR, zero_add, hrest]; omega
        · rw [if_neg hk5, add_zero]; apply Finset.sum_congr rfl; intro j _
          by_cases hjk : j.val < k
          · simp only [hjk, show j.val < k + 1 by omega]
          · simp only [hjk, show ¬ (j.val < k + 1) by omega]
      have hF' : ∀ j : Fin 5, j.val < k + 1 →
          getF5 j.val (if k < 5 then setF5 k (keptList.countP pA) F else F) =
          if ⟨j.val, by omega⟩ ∈ S then 0 else A_vec thresh (S.filter (·.val < j.val)) := by
        intro j hj
        by_cases hk5 : k < 5
        · simp only [hk5, ↓reduceIte]; rw [getF5_setF5_eq hk5 j.isLt]
          by_cases hjk : j.val = k
          · have hSfil : S.filter (·.val < j.val) = S := by
              ext i; simp only [Finset.mem_filter]; exact ⟨And.left, fun hi => ⟨hi, by have := hS i hi; omega⟩⟩
            have hjnot : (⟨j.val, by omega⟩ : Fin 6) ∉ S := by
              have : (⟨j.val, by omega⟩ : Fin 6) = ik := Fin.ext hjk
              rw [this]; exact hik_not
            rw [if_pos hjk, if_neg hjnot, hSfil, hA_eq]
          · rw [if_neg hjk]; exact hF j (by omega)
        · simp only [hk5, ↓reduceIte]; exact hF j (by omega)
      have ih0 := ih (k := k + 1) (by omega) S (fun i hi => by have := hS i hi; omega)
        thresh pA pE hpA (D + if k < 5 then wt5 k * keptList.countP pA else 0)
        (if k < 5 then setF5 k (keptList.countP pA) F else F) hD' hF' (by omega)
      rw [ih0]
      apply Finset.sum_congr rfl; intro r _
      by_cases hE : pE r.val = true
      · simp only [hE, ↓reduceIte]
        rw [extendSum_eq_finset (by omega) S (fun i hi => by have := hS i hi; omega),
            extendSum_eq_finset (by omega) S (fun i hi => by have := hS i hi; omega)]
        apply Finset.sum_congr rfl; intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        have hikT : ik ∉ T := fun hin => by
          have := hT ▸ Finset.mem_filter.mpr ⟨hin, show ik.val < k + 1 by simp only [ik]; omega⟩
          exact hik_not this
        have hpat : ∀ i ∈ T, patch (k + 1) thresh (fun i => (bgsUnrank r i).val) i =
            patch k thresh (fun i => (bgsUnrank r i).val) i := by
          intro i hiT; unfold patch
          have hne : i.val ≠ k := fun h => hikT ((Fin.ext h : i = ik) ▸ hiT)
          by_cases h1 : i.val < k <;> simp only [h1, show (i.val < k + 1) ↔ (i.val < k) by omega, ↓reduceIte]
        have hAeq : A_vec (patch (k + 1) thresh (fun i => (bgsUnrank r i).val)) T =
            A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) T := by
          unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply and_congr_right; intro _
          constructor
          · intro h i hi; rw [← hpat i hi]; exact h i hi
          · intro h i hi; rw [hpat i hi]; exact h i hi
        have hAfil : A_vec (patch (k + 1) thresh (fun i => (bgsUnrank r i).val)) (T.filter (·.val < d.val)) =
            A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (T.filter (·.val < d.val)) := by
          unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply and_congr_right; intro _
          constructor
          · intro h i hi; rw [← hpat i hi.1]; exact h i hi
          · intro h i hi; rw [hpat i hi.1]; exact h i hi
        have hDeq : D_vec (patch (k + 1) thresh (fun i => (bgsUnrank r i).val)) T =
            D_vec (patch k thresh (fun i => (bgsUnrank r i).val)) T := by
          unfold D_vec; apply Finset.sum_congr rfl; intro j _
          split_ifs with hjT
          · rfl
          · congr 1; unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            apply and_congr_right; intro _
            constructor
            · intro h i hi; rw [← hpat i hi.1]; exact h i hi
            · intro h i hi; rw [hpat i hi.1]; exact h i hi
        rw [hAeq, hAfil, hDeq]
      · rw [if_neg hE, if_neg hE]
    · -- Branch 2: k ∈ T
      have hsign : - ((-1 : Int) ^ S.card * ∑ c ∈ Finset.Icc 1 (bgsCap k),
            stepF3Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
              (fun r => pE r && decide (digNat r k = c)) D
              (if k < 5 then setF5 k 0 F else F) m v x d) =
          ∑ c ∈ Finset.Icc 1 (bgsCap k),
            ((-1 : Int) ^ (insert ik S).card *
              stepF3Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
                (fun r => pE r && decide (digNat r k = c)) D
                (if k < 5 then setF5 k 0 F else F) m v x d) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.card_insert_of_notMem hik_not, pow_succ]; ring
      rw [hsign]
      have h_ih_sum : ∀ c ∈ Finset.Icc 1 (bgsCap k),
          (-1 : Int) ^ (insert ik S).card *
            stepF3Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
              (fun r => pE r && decide (digNat r k = c)) D
              (if k < 5 then setF5 k 0 F else F) m v x d =
          ∑ r ∈ keptRanks,
            if pE r.val = true then
              (if (bgsUnrank r ik).val = c then (1 : Int) else 0) *
                extendSum (k + 1) (insert ik S) (fun T => (-1 : Int) ^ T.card *
                  (A_vec (patch (k + 1) (Function.update thresh ik c) (fun i => (bgsUnrank r i).val)) T : Int) ^ v *
                  (if ⟨d.val, by omega⟩ ∈ T then (0 : Int)
                   else (A_vec (patch (k + 1) (Function.update thresh ik c) (fun i => (bgsUnrank r i).val)) (T.filter (·.val < d.val)) : Int)) ^ x *
                  ((D_vec (patch (k + 1) (Function.update thresh ik c) (fun i => (bgsUnrank r i).val)) T : Int) -
                   (if ⟨d.val, by omega⟩ ∈ T then (0 : Int)
                    else (A_vec (patch (k + 1) (Function.update thresh ik c) (fun i => (bgsUnrank r i).val)) (T.filter (·.val < d.val)) : Int))) ^ (m - v - x))
            else 0 := by
        intro c hc
        let th' := Function.update thresh ik c
        have hpA' : ∀ r ∈ keptList, (pA r && decide (digNat r k < c)) =
            decide (∀ i ∈ insert ik S, digNat r i.val < th' i) := by
          intro r hr; rw [hpA r hr]
          by_cases h1 : ∀ i ∈ S, digNat r i.val < thresh i <;> by_cases h2 : digNat r k < c
          · rw [decide_eq_true h1, decide_eq_true h2, Bool.and_self]; symm; rw [decide_eq_true_eq]
            intro i hi; rcases Finset.mem_insert.mp hi with rfl | hiS
            · simpa only [th', Function.update_self, ik] using h2
            · have hne : i ≠ ik := fun h => hik_not (h ▸ hiS)
              simp only [th', Function.update_of_ne hne]; exact h1 i hiS
          · rw [decide_eq_true h1, decide_eq_false h2, Bool.and_false]; symm; rw [decide_eq_false_iff_not]
            intro hall; apply h2; have := hall ik (Finset.mem_insert_self _ _)
            simpa only [th', Function.update_self, ik] using this
          · rw [decide_eq_false h1, decide_eq_true h2, Bool.false_and]; symm; rw [decide_eq_false_iff_not]
            intro hall; apply h1; intro i hiS
            have hne : i ≠ ik := fun h => hik_not (h ▸ hiS)
            have := hall i (Finset.mem_insert_of_mem hiS)
            simpa only [th', Function.update_of_ne hne] using this
          · rw [decide_eq_false h1, decide_eq_false h2, Bool.and_false]; symm; rw [decide_eq_false_iff_not]
            intro hall; apply h2; have := hall ik (Finset.mem_insert_self _ _)
            simpa only [th', Function.update_self, ik] using this
        have hD' : D = ∑ j : Fin 5, if j.val < k + 1 ∧ ⟨j.val, by omega⟩ ∉ insert ik S then
            wt j * A_vec th' ((insert ik S).filter (·.val < j.val)) else 0 := by
          rw [hD]; apply Finset.sum_congr rfl; intro j _
          have hcond : (j.val < k + 1 ∧ ⟨j.val, by omega⟩ ∉ insert ik S) ↔ (j.val < k ∧ ⟨j.val, by omega⟩ ∉ S) := by
            simp only [Finset.mem_insert]; constructor
            · rintro ⟨hj1, hnj⟩
              have hjk : j.val ≠ k := fun h => hnj (Or.inl (Fin.ext h))
              exact ⟨by omega, fun h => hnj (Or.inr h)⟩
            · rintro ⟨hj0, hnj⟩; refine ⟨by omega, ?_⟩
              rintro (heq | hS')
              · have := congrArg Fin.val heq; simp only [ik] at this; omega
              · exact hnj hS'
          by_cases hcR : j.val < k ∧ ⟨j.val, by omega⟩ ∉ S
          · have hcL : j.val < k + 1 ∧ ⟨j.val, by omega⟩ ∉ insert ik S := hcond.mpr hcR
            rw [if_pos hcL, if_pos hcR]; congr 1
            have hfil : (insert ik S).filter (·.val < j.val) = S.filter (·.val < j.val) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
              · rintro ⟨rfl | hi, hij⟩
                · exfalso; simp only [ik] at hij; omega
                · exact ⟨hi, hij⟩
              · rintro ⟨hi, hij⟩; exact ⟨Or.inr hi, hij⟩
            rw [hfil]; unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            apply and_congr_right; intro _
            constructor <;> intro h i hi
            · by_cases hiS : i ∈ S.filter (·.val < j.val)
              · have hne : i ≠ ik := fun h' => hik_not (h' ▸ (Finset.mem_filter.mp hiS).1)
                have := h i hi; simpa only [th', Function.update_of_ne hne] using this
              · exact absurd (Finset.mem_filter.mpr hi) hiS
            · by_cases hiS : i ∈ S.filter (·.val < j.val)
              · have hne : i ≠ ik := fun h' => hik_not (h' ▸ (Finset.mem_filter.mp hiS).1)
                have := h i hi; simpa only [th', Function.update_of_ne hne] using this
              · exact absurd (Finset.mem_filter.mpr hi) hiS
          · rw [if_neg (fun h => hcR (hcond.mp h)), if_neg hcR]
        have hF' : ∀ j : Fin 5, j.val < k + 1 →
            getF5 j.val (if k < 5 then setF5 k 0 F else F) =
            if ⟨j.val, by omega⟩ ∈ insert ik S then 0 else A_vec th' ((insert ik S).filter (·.val < j.val)) := by
          intro j hj
          by_cases hk5 : k < 5
          · simp only [hk5, ↓reduceIte]; rw [getF5_setF5_eq hk5 j.isLt]
            by_cases hjk : j.val = k
            · have hjmem : (⟨j.val, by omega⟩ : Fin 6) ∈ insert ik S := Finset.mem_insert.mpr (Or.inl (Fin.ext hjk))
              rw [if_pos hjk, if_pos hjmem]
            · rw [if_neg hjk]
              have hnotmem : ((⟨j.val, by omega⟩ : Fin 6) ∈ insert ik S) ↔ ((⟨j.val, by omega⟩ : Fin 6) ∈ S) := by
                simp only [Finset.mem_insert]; constructor
                · rintro (heq | hs)
                  · exfalso; have := congrArg Fin.val heq; simp only [ik] at this; exact hjk this
                  · exact hs
                · exact Or.inr
              have hfil : (insert ik S).filter (·.val < j.val) = S.filter (·.val < j.val) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
                · rintro ⟨rfl | hi, hij⟩
                  · exfalso; simp only [ik] at hij; omega
                  · exact ⟨hi, hij⟩
                · rintro ⟨hi, hij⟩; exact ⟨Or.inr hi, hij⟩
              rw [hF j (by omega)]
              by_cases hs1 : (⟨j.val, by omega⟩ : Fin 6) ∈ S
              · rw [if_pos hs1, if_pos (hnotmem.mpr hs1)]
              · rw [if_neg hs1, if_neg (fun h => hs1 (hnotmem.mp h)), hfil]
                unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                apply and_congr_right; intro _
                constructor <;> intro h i hi
                · by_cases hiS : i ∈ S.filter (·.val < j.val)
                  · have hne : i ≠ ik := fun h' => hik_not (h' ▸ (Finset.mem_filter.mp hiS).1)
                    have := h i hi; simpa only [th', Function.update_of_ne hne] using this
                  · exact absurd (Finset.mem_filter.mpr hi) hiS
                · by_cases hiS : i ∈ S.filter (·.val < j.val)
                  · have hne : i ≠ ik := fun h' => hik_not (h' ▸ (Finset.mem_filter.mp hiS).1)
                    have := h i hi; simpa only [th', Function.update_of_ne hne] using this
                  · exact absurd (Finset.mem_filter.mpr hi) hiS
          · simp only [hk5, ↓reduceIte]
            have hnot : (⟨j.val, by omega⟩ : Fin 6) ≠ ik := fun h => by
              have := congrArg Fin.val h; simp only [ik] at this; omega
            have hjnot : ((⟨j.val, by omega⟩ : Fin 6) ∈ insert ik S) ↔ ((⟨j.val, by omega⟩ : Fin 6) ∈ S) := by
              simp only [Finset.mem_insert, hnot, false_or]
            have hfil : (insert ik S).filter (·.val < j.val) = S.filter (·.val < j.val) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
              · rintro ⟨rfl | hi, hij⟩
                · exfalso; simp only [ik] at hij; omega
                · exact ⟨hi, hij⟩
              · rintro ⟨hi, hij⟩; exact ⟨Or.inr hi, hij⟩
            rw [hF j (by omega)]
            by_cases hs1 : (⟨j.val, by omega⟩ : Fin 6) ∈ S
            · rw [if_pos hs1, if_pos (hjnot.mpr hs1)]
            · rw [if_neg hs1, if_neg (fun h => hs1 (hjnot.mp h)), hfil]
              unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              apply and_congr_right; intro _
              constructor <;> intro h i hi
              · by_cases hiS : i ∈ S.filter (·.val < j.val)
                · have hne : i ≠ ik := fun h' => hik_not (h' ▸ (Finset.mem_filter.mp hiS).1)
                  have := h i hi; simpa only [th', Function.update_of_ne hne] using this
                · exact absurd (Finset.mem_filter.mpr hi) hiS
              · by_cases hiS : i ∈ S.filter (·.val < j.val)
                · have hne : i ≠ ik := fun h' => hik_not (h' ▸ (Finset.mem_filter.mp hiS).1)
                  have := h i hi; simpa only [th', Function.update_of_ne hne] using this
                · exact absurd (Finset.mem_filter.mpr hi) hiS
        have hS' : ∀ i ∈ insert ik S, i.val < k + 1 := fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · simp only [ik]; omega
          · have := hS i hi'; omega
        have ihC := ih (k := k + 1) (by omega) (insert ik S) hS' th'
          (fun r => pA r && decide (digNat r k < c)) (fun r => pE r && decide (digNat r k = c))
          hpA' D (if k < 5 then setF5 k 0 F else F) hD' hF' (by omega)
        rw [ihC]
        apply Finset.sum_congr rfl; intro r _
        have hdr : digNat r.val k = (bgsUnrank r ik).val := digNat_fin r ik
        by_cases hEr : pE r.val = true
        · by_cases hcr : (bgsUnrank r ik).val = c
          · rw [if_pos hEr, if_pos hcr, one_mul,
              if_pos (by simp only [hEr, hdr, hcr, decide_true, Bool.and_self])]
          · rw [if_pos hEr, if_neg hcr, zero_mul,
              if_neg (by simp only [hEr, hdr, decide_eq_false hcr, Bool.true_and, Bool.false_eq_true, not_false_eq_true])]
        · rw [if_neg hEr, if_neg (by intro h; exact hEr (Bool.and_eq_true _ _ |>.mp h).1)]
      rw [Finset.sum_congr rfl h_ih_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      by_cases hE : pE r.val = true
      · simp only [hE, ↓reduceIte]
        by_cases hrz : (bgsUnrank r ik).val = 0
        · rw [Finset.sum_eq_zero (fun c hc => by have hc1 := (Finset.mem_Icc.mp hc).1; rw [hrz, if_neg (by omega), zero_mul]),
            extendSum_eq_finset (by omega) (insert ik S) (fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · simp only [ik]; omega
            · have := hS i hi'; omega)]
          symm; apply Finset.sum_eq_zero; intro T hT
          have hikT : ik ∈ T :=
            (Finset.mem_filter.mp ((Finset.mem_filter.mp hT).2 ▸ Finset.mem_insert_self ik S)).1
          have hA0 : A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) T = 0 := by
            unfold A_vec; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _ hbad
            have hlt := hbad ik hikT
            simp only [patch, show ¬ (ik.val < k) by simp only [ik]; omega, ↓reduceIte, hrz] at hlt
            omega
          rw [hA0, Nat.cast_zero, zero_pow (Nat.ne_of_gt hv), mul_zero, zero_mul, zero_mul]
        · have hrmem : (bgsUnrank r ik).val ∈ Finset.Icc 1 (bgsCap k) := by
            rw [Finset.mem_Icc]; exact ⟨Nat.pos_of_ne_zero hrz, bgsUnrank_cap r ik⟩
          have hS' : ∀ i ∈ insert ik S, i.val < k + 1 := fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · simp only [ik]; omega
            · have := hS i hi'; omega
          rw [Finset.sum_eq_single (bgsUnrank r ik).val]
          · simp only [↓reduceIte, one_mul]
            rw [extendSum_eq_finset (by omega) (insert ik S) hS',
              extendSum_eq_finset (by omega) (insert ik S) hS']
            apply Finset.sum_congr rfl; intro T _
            have hpat : ∀ i ∈ T, patch (k + 1) (Function.update thresh ik (bgsUnrank r ik).val) (fun i => (bgsUnrank r i).val) i =
                patch k thresh (fun i => (bgsUnrank r i).val) i := by
              intro i _; unfold patch
              by_cases heq : i = ik
              · subst heq; simp only [ik, ↓reduceIte, Nat.lt_succ_self, Nat.lt_irrefl, Function.update_self]
              · have hne : i.val ≠ k := fun h => heq (Fin.ext h)
                by_cases h1 : i.val < k
                · simp only [h1, show i.val < k + 1 by omega, ↓reduceIte, Function.update_of_ne heq]
                · simp only [h1, show ¬ (i.val < k + 1) by omega, ↓reduceIte]
            have hAeq : A_vec (patch (k + 1) (Function.update thresh ik (bgsUnrank r ik).val) (fun i => (bgsUnrank r i).val)) T =
                A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) T := by
              unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              apply and_congr_right; intro _
              constructor
              · intro h i hi; rw [← hpat i hi]; exact h i hi
              · intro h i hi; rw [hpat i hi]; exact h i hi
            have hAfil : A_vec (patch (k + 1) (Function.update thresh ik (bgsUnrank r ik).val) (fun i => (bgsUnrank r i).val)) (T.filter (·.val < d.val)) =
                A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (T.filter (·.val < d.val)) := by
              unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              apply and_congr_right; intro _
              constructor
              · intro h i hi; rw [← hpat i hi.1]; exact h i hi
              · intro h i hi; rw [hpat i hi.1]; exact h i hi
            have hDeq : D_vec (patch (k + 1) (Function.update thresh ik (bgsUnrank r ik).val) (fun i => (bgsUnrank r i).val)) T =
                D_vec (patch k thresh (fun i => (bgsUnrank r i).val)) T := by
              unfold D_vec; apply Finset.sum_congr rfl; intro j _
              split_ifs with hjT
              · rfl
              · congr 1; unfold A_vec; congr 1; ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                apply and_congr_right; intro _
                constructor
                · intro h i hi; rw [← hpat i hi.1]; exact h i hi
                · intro h i hi; rw [hpat i hi.1]; exact h i hi
            rw [hAeq, hAfil, hDeq]
          · intro c _ hnc; rw [if_neg (Ne.symm hnc), zero_mul]
          · intro hnm; exact absurd hrmem hnm
      · simp only [eq_false hE, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]

theorem stepF3Spec_eq_ieF3Sum {m v x : Nat} (d : Fin 5) (hv : 1 ≤ v) :
    stepF3Spec 0 (fun _ => true) (fun _ => true) 0 (0, 0, 0, 0, 0) m v x d = ieF3Sum m v x d := by
  have h := stepF3Spec_eq_tailSum (k := 0) (by omega) ∅ (fun _ hi => by simp only [Finset.notMem_empty] at hi)
    (fun _ => 0) (fun _ => true) (fun _ => true)
    (fun _ _ => by simp only [Finset.notMem_empty, false_imp_iff, forall_const, decide_true])
    0 (0, 0, 0, 0, 0) m v x d hv (by simp only [Nat.not_lt_zero, false_and, ↓reduceIte, Finset.sum_const_zero])
    (fun j hj => by omega)
  simp only [Finset.card_empty, pow_zero, one_mul, ↓reduceIte, extendSum_0] at h
  rw [h]; unfold ieF3Sum; apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro T _
  have hpatch : patch 0 (fun _ => 0) (fun i => (bgsUnrank r i).val) = fun i => (bgsUnrank r i).val := by
    funext i; simp only [patch, Nat.not_lt_zero, ↓reduceIte]
  rw [hpatch]; simp only [A_vec_bgsUnrank, D_vec_bgsUnrank]
  unfold F_count D62_count
  have hle := F_count_le_D_count r T d
  have hfc : (F_count r T d : Int) =
      if ⟨d.val, by omega⟩ ∈ T then 0 else (A_count (bgsUnrank r) (T.filter (·.val < d.val)) : Int) := by
    unfold F_count; split_ifs with h <;> simp only [Nat.cast_zero]
  rw [Int.ofNat_sub hle, hfc]
  split_ifs <;> simp only [Nat.cast_zero]

theorem f3EvalList_pairBound :
    PairBound 260 (f3EvalList f3Lvl2All) F3_LIMB_BOUND (f3SpecOf ieF3Sum) := by
  rw [← f3Step0_eq_f3EvalList]
  refine pairBound_congr f3Step0_pairBound fun i _ => ?_
  unfold f3SpecOf; dsimp only; split_ifs with hd
  · unfold f3BlockSpecOf
    by_cases h1 : i % 52 < 10
    · simp only [h1, ↓reduceIte]; exact stepF3Spec_eq_ieF3Sum _ (by omega)
    · by_cases h2 : i % 52 < 19
      · simp only [h1, h2, ↓reduceIte]; exact stepF3Spec_eq_ieF3Sum _ (by omega)
      · by_cases h3 : i % 52 < 28
        · simp only [h1, h2, h3, ↓reduceIte]; exact stepF3Spec_eq_ieF3Sum _ (by omega)
        · by_cases h4 : i % 52 < 36
          · simp only [h1, h2, h3, h4, ↓reduceIte]; exact stepF3Spec_eq_ieF3Sum _ (by omega)
          · by_cases h5 : i % 52 < 44
            · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; exact stepF3Spec_eq_ieF3Sum _ (by omega)
            · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; exact stepF3Spec_eq_ieF3Sum _ (by omega)
  · rfl

end SpecF3

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

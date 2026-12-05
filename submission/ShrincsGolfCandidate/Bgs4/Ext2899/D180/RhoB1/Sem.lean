import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalDefs
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal_D180

/-!
# RHO-B1 · Semantic IE numerators for `f2`, `F3`, `J` (`9L5` butterfly, `K = 2300`)

Defines exact owner-tree inclusion–exclusion numerators over `keptRanks : Finset (Fin 6804)`:
- `ieF2Sum m v` (`ℓ₁ = ℓ₂`, coincident target leaves via `max (e₁, e₂)`)
- `ieF3Sum m v x d` (`d : Fin 5`, target `ℓ₁` + diverged sibling `ℓ₂` with `30` remaining leaves)
- `ieJSum m v₁ v₂ d` (`d : Fin 5`, pair of targets `(ℓ₁, e₁)`, `(ℓ₂, e₂)` diverging at `d`)
and connects them to `priorCoversReq`. Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal
open scoped BigOperators

/-- Edge leaf-subtree weight `2^(4 - j)` for divergence depth `j : Fin 5`. -/
def wt (j : Fin 5) : Nat := 2 ^ (4 - j.val)

theorem wt_pos (j : Fin 5) : 1 ≤ wt j := Nat.one_le_two_pow

theorem sum_wt : ∑ j : Fin 5, wt j = 31 := by decide

/-- Prior count at the target leaf failing coordinates in `S` against threshold vector `e : Fin 6 → Nat`. -/
def A_vec (e : Fin 6 → Nat) (S : Finset (Fin 6)) : Nat :=
  (keptRanks.filter fun x => ∀ i ∈ S, (bgsUnrank x i).val < e i).card

/-- Total prior count across the `31` non-target leaves failing coordinates in `S` against `e`. -/
def D_vec (e : Fin 6 → Nat) (S : Finset (Fin 6)) : Nat :=
  ∑ j : Fin 5, if ⟨j.val, by omega⟩ ∈ S then 0 else wt j * A_vec e (S.filter (·.val < j.val))

theorem A_vec_bgsUnrank (r : Fin BGS_N) (S : Finset (Fin 6)) :
    A_vec (fun i => (bgsUnrank r i).val) S = A_count (bgsUnrank r) S := rfl

theorem D_vec_bgsUnrank (r : Fin BGS_N) (S : Finset (Fin 6)) :
    D_vec (fun i => (bgsUnrank r i).val) S = D_count (bgsUnrank r) S := rfl

/-! ### 1. Coincident-leaf `f2`: `max` target threshold -/

def maxD (r1 r2 : Fin BGS_N) : Fin 6 → Nat :=
  fun i => max (bgsUnrank r1 i).val (bgsUnrank r2 i).val

def priorCoversMax (target : Fin 32 × (Fin 6 → Nat)) (prior : Fin 32 × BgsDigits) (i : Fin 6) : Prop :=
  if hi : i.val < 5 then
    divergesAt ⟨i.val, hi⟩ prior.1 target.1 ∨
      (sharesPrefix (i.val + 1) prior.1 target.1 ∧ target.2 i ≤ (prior.2 i).val)
  else
    prior.1 = target.1 ∧ target.2 i ≤ (prior.2 i).val

private theorem max_le_prop {P Q : Prop} {a b c : Nat} :
    ((P ∨ Q ∧ a ≤ c) ∧ (P ∨ Q ∧ b ≤ c)) ↔ (P ∨ Q ∧ max a b ≤ c) := by
  rw [max_le_iff]; tauto

private theorem eq_and_max_le_prop {P : Prop} {a b c : Nat} :
    ((P ∧ a ≤ c) ∧ (P ∧ b ≤ c)) ↔ (P ∧ max a b ≤ c) := by
  rw [max_le_iff]; tauto

theorem pair_covers_iff_max (r1 r2 : Fin BGS_N) (targetLeaf : Fin 32) (prior : Fin 32 × BgsDigits)
    (i : Fin 6) :
    (priorCoversReq (targetLeaf, bgsUnrank r1) prior i ∧
      priorCoversReq (targetLeaf, bgsUnrank r2) prior i) ↔
      priorCoversMax (targetLeaf, maxD r1 r2) prior i := by
  unfold priorCoversReq priorCoversMax maxD
  split_ifs with hi
  · exact @max_le_prop (divergesAt ⟨i.val, hi⟩ prior.1 targetLeaf)
      (sharesPrefix (i.val + 1) prior.1 targetLeaf)
      (bgsUnrank r1 i).val (bgsUnrank r2 i).val (prior.2 i).val
  · exact @eq_and_max_le_prop (prior.1 = targetLeaf)
      (bgsUnrank r1 i).val (bgsUnrank r2 i).val (prior.2 i).val

def ieF2Sum (m v : Nat) : Int :=
  ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, ∑ S : Finset (Fin 6),
    (-1 : Int) ^ S.card * (A_vec (maxD r1 r2) S : Int) ^ v * (D_vec (maxD r1 r2) S : Int) ^ (m - v)

/-! ### 2. Diverged single-target cross term `F3` (`d : Fin 5`) -/

def F_count (r : Fin BGS_N) (S : Finset (Fin 6)) (d : Fin 5) : Nat :=
  if ⟨d.val, by omega⟩ ∈ S then 0 else A_count (bgsUnrank r) (S.filter (·.val < d.val))

theorem F_count_le_D_count (r : Fin BGS_N) (S : Finset (Fin 6)) (d : Fin 5) :
    F_count r S d ≤ D_count (bgsUnrank r) S := by
  unfold F_count D_count
  split_ifs with hd
  · exact Nat.zero_le _
  · have hle := Finset.single_le_sum (f := fun j : Fin 5 =>
        if ⟨j.val, by omega⟩ ∈ S then 0 else 2 ^ (4 - j.val) * A_count (bgsUnrank r) (S.filter (·.val < j.val)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
    simp only [hd, ↓reduceIte] at hle
    have hpow : 1 ≤ 2 ^ (4 - d.val) := Nat.one_le_two_pow
    exact le_trans (Nat.le_mul_of_pos_left _ hpow) hle

def D62_count (r : Fin BGS_N) (S : Finset (Fin 6)) (d : Fin 5) : Nat :=
  D_count (bgsUnrank r) S - F_count r S d

def ieF3Sum (m v x : Nat) (d : Fin 5) : Int :=
  ∑ r ∈ keptRanks, ∑ S : Finset (Fin 6),
    (-1 : Int) ^ S.card * (A_count (bgsUnrank r) S : Int) ^ v *
      (F_count r S d : Int) ^ x * (D62_count r S d : Int) ^ (m - v - x)

/-! ### 3. Diverged two-target joint term `J` (`d : Fin 5`) -/

def mix (d : Fin 5) (r1 r2 : Fin BGS_N) : Fin 6 → Nat :=
  fun i => if i.val < d.val then max (bgsUnrank r1 i).val (bgsUnrank r2 i).val else (bgsUnrank r1 i).val

def SL_set (d : Fin 5) : Finset (Finset (Fin 6)) :=
  (Finset.univ : Finset (Finset (Fin 6))).filter fun S => ∀ i ∈ S, i.val < d.val

def Sh_set (d : Fin 5) : Finset (Finset (Fin 6)) :=
  (Finset.univ : Finset (Finset (Fin 6))).filter fun S => ∀ i ∈ S, d.val < i.val

def Rj_low (d : Fin 5) (r1 r2 : Fin BGS_N) (SL : Finset (Fin 6)) : Nat :=
  ∑ j : Fin 5, if j.val < d.val ∧ ⟨j.val, by omega⟩ ∉ SL then
    wt j * A_vec (mix d r1 r2) (SL.filter (·.val < j.val)) else 0

def Ah (d : Fin 5) (r1 r2 : Fin BGS_N) (SL S1 : Finset (Fin 6)) : Nat :=
  ∑ j : Fin 5, if d.val < j.val ∧ ⟨j.val, by omega⟩ ∉ S1 then
    wt j * A_vec (mix d r1 r2) ((SL ∪ S1).filter (·.val < j.val)) else 0

def ieJSum (m v1 v2 : Nat) (d : Fin 5) : Int :=
  ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks,
    ∑ SL ∈ SL_set d, ∑ S1 ∈ Sh_set d, ∑ S2 ∈ Sh_set d,
      (-1 : Int) ^ (SL.card + S1.card + S2.card) *
        (A_vec (mix d r1 r2) (SL ∪ S1) : Int) ^ v1 *
        (A_vec (mix d r2 r1) (SL ∪ S2) : Int) ^ v2 *
        ((Rj_low d r1 r2 SL + Ah d r1 r2 SL S1 + Ah d r2 r1 SL S2 : Nat) : Int) ^ (m - v1 - v2)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

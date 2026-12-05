import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.F2Bridge

/-!
# RHO-B1 · Degree-indexed `VecBound`, unpacked pair arithmetic, and `H`/`J` slot bounds (`9L5`, `K = 2300`)
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal
open scoped BigOperators

/-! ### 1. Degree-indexed `VecBound` and `pack_split` -/

theorem pack_split {A B : Nat} (f : Nat → Nat) :
    pack (A + B) f = pack A f + XB ^ A * pack B (fun i => f (A + i)) := by
  unfold pack
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro i _; rw [pow_add]; ring

def VecBound (M : Nat) (p : Nat × Nat) (B : Nat → Nat) (spec : Nat → Int) : Prop :=
  ∃ f g : Nat → Nat,
    (∀ i < M, f i ≤ B i) ∧
    (∀ i < M, g i ≤ B i) ∧
    p.1 = pack M f ∧
    p.2 = pack M g ∧
    (∀ i < M, (f i : Int) - (g i : Int) = spec i)

theorem vecBound_zero (M : Nat) (B : Nat → Nat) :
    VecBound M (0, 0) B (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => 0, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
    (pack_zero M).symm, (pack_zero M).symm, fun _ _ => rfl⟩

theorem vecBound_add {M : Nat} {p1 p2 : Nat × Nat} {B1 B2 : Nat → Nat} {s1 s2 : Nat → Int}
    (h1 : VecBound M p1 B1 s1) (h2 : VecBound M p2 B2 s2) :
    VecBound M (pairAdd p1 p2) (fun i => B1 i + B2 i) (fun i => s1 i + s2 i) := by
  rcases h1 with ⟨f1, g1, hf1, hg1, hp1a, hp1b, hs1⟩
  rcases h2 with ⟨f2, g2, hf2, hg2, hp2a, hp2b, hs2⟩
  refine ⟨fun i => f1 i + f2 i, fun i => g1 i + g2 i, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; exact Nat.add_le_add (hf1 i hi) (hf2 i hi)
  · intro i hi; exact Nat.add_le_add (hg1 i hi) (hg2 i hi)
  · simp only [pairAdd, hp1a, hp2a, pack_add]
  · simp only [pairAdd, hp1b, hp2b, pack_add]
  · intro i hi; push_cast; rw [← hs1 i hi, ← hs2 i hi]; ring

theorem vecBound_smul {M c : Nat} {p : Nat × Nat} {B : Nat → Nat} {s : Nat → Int}
    (h : VecBound M p B s) :
    VecBound M (c * p.1, c * p.2) (fun i => c * B i) (fun i => (c : Int) * s i) := by
  rcases h with ⟨f, g, hf, hg, hpa, hpb, hs⟩
  refine ⟨fun i => c * f i, fun i => c * g i, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; exact Nat.mul_le_mul_left c (hf i hi)
  · intro i hi; exact Nat.mul_le_mul_left c (hg i hi)
  · simp only [hpa, pack_smul]
  · simp only [hpb, pack_smul]
  · intro i hi; push_cast; rw [← hs i hi]; ring

theorem vecBound_swap {M : Nat} {p : Nat × Nat} {B : Nat → Nat} {s : Nat → Int}
    (h : VecBound M p B s) :
    VecBound M (pairSwap p) B (fun i => - s i) := by
  rcases h with ⟨f, g, hf, hg, hpa, hpb, hs⟩
  refine ⟨g, f, hg, hf, hpb, hpa, fun i hi => ?_⟩
  dsimp only; rw [← hs i hi]; ring

theorem vecBound_congr {M : Nat} {p : Nat × Nat} {B : Nat → Nat} {s1 s2 : Nat → Int}
    (h : VecBound M p B s1) (hs : ∀ i < M, s1 i = s2 i) :
    VecBound M p B s2 := by
  rcases h with ⟨f, g, hf, hg, hpa, hpb, hspec⟩
  exact ⟨f, g, hf, hg, hpa, hpb, fun i hi => (hspec i hi).trans (hs i hi)⟩

theorem vecBound_mono {M : Nat} {B1 B2 : Nat → Nat} {p : Nat × Nat} {s : Nat → Int}
    (hB : ∀ i < M, B1 i ≤ B2 i) (h : VecBound M p B1 s) :
    VecBound M p B2 s := by
  rcases h with ⟨f, g, hf, hg, hpa, hpb, hspec⟩
  exact ⟨f, g, fun i hi => le_trans (hf i hi) (hB i hi), fun i hi => le_trans (hg i hi) (hB i hi),
    hpa, hpb, hspec⟩

theorem vecBound_sum {α : Type} (s : Finset α) (M : Nat)
    (f : α → Nat × Nat) (Bf : α → Nat → Nat) (spec : α → Nat → Int)
    (hf : ∀ x ∈ s, VecBound M (f x) (Bf x) (spec x)) :
    VecBound M (∑ x ∈ s, (f x).1, ∑ x ∈ s, (f x).2)
      (fun i => ∑ x ∈ s, Bf x i) (fun i => ∑ x ∈ s, spec x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact vecBound_zero M _
  | @insert a s' ha ih =>
    have haB := hf a (Finset.mem_insert_self a s')
    have hsB := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hadd := vecBound_add haB hsB
    simp only [pairAdd, Finset.sum_insert ha] at hadd ⊢
    exact hadd

theorem vecBound_foldl_const {α : Type} (l : List α) (M : Nat)
    (f : α → Nat × Nat) (B : Nat → Nat) (spec : α → Nat → Int)
    (hf : ∀ x ∈ l, VecBound M (f x) B (spec x)) :
    VecBound M (l.foldl (fun acc x => pairAdd acc (f x)) (0, 0))
      (fun i => l.length * B i) (fun i => (l.map fun x => spec x i).sum) := by
  induction l with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, List.map_nil, List.sum_nil]
    exact vecBound_zero M _
  | cons x xs ih =>
    rw [List.foldl_cons]
    have h0 : pairAdd (0, 0) (f x) = f x := by simp only [pairAdd, Nat.zero_add]
    rw [h0, foldl_pairAdd_init]
    have hx := hf x (List.mem_cons_self ..)
    have hxs := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
    have hadd := vecBound_add hx hxs
    refine vecBound_congr (vecBound_mono (fun i _ => ?_) hadd) (fun i _ => ?_)
    · simp only [List.length_cons, Nat.succ_mul, Nat.add_comm]; exact le_rfl
    · simp only [List.map_cons, List.sum_cons]

section SpecPk320
attribute [local irreducible] BASE320 XB

theorem spec_eq_pk320_of_vecBound {M : Nat} {p : Nat × Nat} {B : Nat → Nat} {spec : Nat → Int}
    {wPos wNeg : List Nat}
    (hv : VecBound M p B spec) (hB : ∀ i < M, B i < XB)
    (hp : p = (pk320 wPos, pk320 wNeg))
    (hlp : wPos.length = M) (hln : wNeg.length = M)
    (hltp : wPos.all (· < BASE320) = true) (hltn : wNeg.all (· < BASE320) = true) :
    ∀ i < M, spec i = (wPos.getD i 0 : Int) - (wNeg.getD i 0 : Int) := by
  rcases hv with ⟨f, g, hfB, hgB, hp1, hp2, hspec⟩
  have hp1' : pack M f = pk320 wPos := by rw [← hp1, hp]
  have hp2' : pack M g = pk320 wNeg := by rw [← hp2, hp]
  have hfp : ∀ i < M, f i < XB := fun i hi => lt_of_le_of_lt (hfB i hi) (hB i hi)
  have hgp : ∀ i < M, g i < XB := fun i hi => lt_of_le_of_lt (hgB i hi) (hB i hi)
  have hbase : BASE320 = XB := by unfold XB; rfl
  have hwp : ∀ w ∈ wPos, w < XB := fun w hw => by
    have := of_decide_eq_true (List.all_eq_true.mp hltp w hw)
    rwa [← hbase]
  have hwn : ∀ w ∈ wNeg, w < XB := fun w hw => by
    have := of_decide_eq_true (List.all_eq_true.mp hltn w hw)
    rwa [← hbase]
  intro i hi
  have df := div_mod_pack M f hfp i hi
  have dg := div_mod_pack M g hgp i hi
  have dp := div_mod_pk320 wPos hwp i (by omega)
  have dn := div_mod_pk320 wNeg hwn i (by omega)
  rw [hp1'] at df; rw [hp2'] at dg
  rw [← hspec i hi, ← df, dp, ← dg, dn]

/-! ### 2. Pair unpacking & pair bilinear ops -/

def unpkPairsAux (pos neg : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => (pos % XB, neg % XB) :: unpkPairsAux (pos / XB) (neg / XB) n

def unpkPairs (M : Nat) (p : Nat × Nat) : List (Nat × Nat) :=
  unpkPairsAux p.1 p.2 M

theorem unpkPairsAux_length (pos neg : Nat) : ∀ M, (unpkPairsAux pos neg M).length = M
  | 0 => rfl
  | n + 1 => by simp only [unpkPairsAux, List.length_cons, unpkPairsAux_length _ _ n]

theorem unpkPairsAux_getD :
    ∀ M pos neg i, i < M →
      (unpkPairsAux pos neg M).getD i (0, 0) = (pos / XB ^ i % XB, neg / XB ^ i % XB)
  | 0, _, _, _, hi => by omega
  | n + 1, pos, neg, 0, _ => by
    simp only [unpkPairsAux, List.getD_cons_zero, pow_zero, Nat.div_one]
  | n + 1, pos, neg, k + 1, hk => by
    simp only [unpkPairsAux, List.getD_cons_succ]
    rw [unpkPairsAux_getD n (pos / XB) (neg / XB) k (by omega)]
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm XB (XB ^ k), ← pow_succ]

theorem vecBound_unpkPairs {M : Nat} {p : Nat × Nat} {B : Nat → Nat} {spec : Nat → Int}
    (hv : VecBound M p B spec) (hB : ∀ i < M, B i < XB) (i : Nat) (hi : i < M) :
    ((unpkPairs M p).getD i (0, 0)).1 ≤ B i ∧
    ((unpkPairs M p).getD i (0, 0)).2 ≤ B i ∧
    (((unpkPairs M p).getD i (0, 0)).1 : Int) - (((unpkPairs M p).getD i (0, 0)).2 : Int) = spec i := by
  rcases hv with ⟨f, g, hfB, hgB, hp1, hp2, hspec⟩
  have hfp : ∀ j < M, f j < XB := fun j hj => lt_of_le_of_lt (hfB j hj) (hB j hj)
  have hgp : ∀ j < M, g j < XB := fun j hj => lt_of_le_of_lt (hgB j hj) (hB j hj)
  have df := div_mod_pack M f hfp i hi
  have dg := div_mod_pack M g hgp i hi
  rw [unpkPairs, unpkPairsAux_getD M p.1 p.2 i hi, hp1, hp2, df, dg]
  exact ⟨hfB i hi, hgB i hi, hspec i hi⟩

end SpecPk320

def pmul (a b : Nat × Nat) : Nat × Nat := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def psmul (c : Nat) (a : Nat × Nat) : Nat × Nat := (c * a.1, c * a.2)

theorem pmul_val (a b : Nat × Nat) :
    ((pmul a b).1 : Int) - ((pmul a b).2 : Int) = ((a.1 : Int) - (a.2 : Int)) * ((b.1 : Int) - (b.2 : Int)) := by
  simp only [pmul]; push_cast; ring

theorem pmul_bound {a b : Nat × Nat} {Ba Bb : Nat}
    (ha1 : a.1 ≤ Ba) (ha2 : a.2 ≤ Ba) (hb1 : b.1 ≤ Bb) (hb2 : b.2 ≤ Bb) :
    (pmul a b).1 ≤ 2 * (Ba * Bb) ∧ (pmul a b).2 ≤ 2 * (Ba * Bb) := by
  simp only [pmul]
  have h11 := Nat.mul_le_mul ha1 hb1
  have h22 := Nat.mul_le_mul ha2 hb2
  have h12 := Nat.mul_le_mul ha1 hb2
  have h21 := Nat.mul_le_mul ha2 hb1
  constructor <;> omega

theorem psmul_val (c : Nat) (a : Nat × Nat) :
    ((psmul c a).1 : Int) - ((psmul c a).2 : Int) = (c : Int) * ((a.1 : Int) - (a.2 : Int)) := by
  simp only [psmul]; push_cast; ring

theorem psmul_bound {c : Nat} {a : Nat × Nat} {B : Nat} (h1 : a.1 ≤ B) (h2 : a.2 ≤ B) :
    (psmul c a).1 ≤ c * B ∧ (psmul c a).2 ≤ c * B :=
  ⟨Nat.mul_le_mul_left c h1, Nat.mul_le_mul_left c h2⟩

def combT : Nat → Nat → Nat
  | _, 0 => 1
  | 1, 1 => 1
  | 2, 1 => 2 | 2, 2 => 1
  | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 1
  | 4, 1 => 4 | 4, 2 => 6 | 4, 3 => 4 | 4, 4 => 1
  | 5, 1 => 5 | 5, 2 => 10 | 5, 3 => 10 | 5, 4 => 5 | 5, 5 => 1
  | 6, 1 => 6 | 6, 2 => 15 | 6, 3 => 20 | 6, 4 => 15 | 6, 5 => 6 | 6, 6 => 1
  | 7, 1 => 7 | 7, 2 => 21 | 7, 3 => 35 | 7, 4 => 35 | 7, 5 => 21 | 7, 6 => 7 | 7, 7 => 1
  | 8, 1 => 8 | 8, 2 => 28 | 8, 3 => 56 | 8, 4 => 70 | 8, 5 => 56 | 8, 6 => 28 | 8, 7 => 8 | 8, 8 => 1
  | _, _ => 0

private theorem combT_eq_all :
    ∀ (r k : Fin 9), k.val ≤ r.val → combT r.val k.val = Nat.choose r.val k.val := by decide

theorem combT_eq_choose {r k : Nat} (hr : r ≤ 8) (hk : k ≤ r) : combT r k = Nat.choose r k :=
  combT_eq_all ⟨r, by omega⟩ ⟨k, by omega⟩ hk

/-! ### 3. `H` (`24` slots) and `J` (`46` slots) index layouts and tight degree bounds -/

def hIdx24 (v k : Nat) : Nat :=
  if v == 1 then k else if v == 2 then 9 + k else 17 + k

def hSlotV (i : Nat) : Nat := if i < 9 then 1 else if i < 17 then 2 else 3
def hSlotK (i : Nat) : Nat := if i < 9 then i else if i < 17 then i - 9 else i - 17

def hSpecOf (g : Nat → Nat → Int) (i : Nat) : Int :=
  if i < 9 then g 1 i else if i < 17 then g 2 (i - 9) else g 3 (i - 17)

theorem hSpecOf_zero (i : Nat) : hSpecOf (fun _ _ => 0) i = 0 := by
  unfold hSpecOf; split_ifs <;> rfl

theorem hSpecOf_add (g1 g2 : Nat → Nat → Int) (i : Nat) :
    hSpecOf (fun v k => g1 v k + g2 v k) i = hSpecOf g1 i + hSpecOf g2 i := by
  unfold hSpecOf; split_ifs <;> rfl

theorem hSpecOf_sub (g1 g2 : Nat → Nat → Int) (i : Nat) :
    hSpecOf (fun v k => g1 v k - g2 v k) i = hSpecOf g1 i - hSpecOf g2 i := by
  unfold hSpecOf; split_ifs <;> rfl

theorem hSpecOf_neg (g : Nat → Nat → Int) (i : Nat) :
    hSpecOf (fun v k => - g v k) i = - hSpecOf g i := by
  unfold hSpecOf; split_ifs <;> rfl

theorem hSpecOf_smul (c : Int) (g : Nat → Nat → Int) (i : Nat) :
    hSpecOf (fun v k => c * g v k) i = c * hSpecOf g i := by
  unfold hSpecOf; split_ifs <;> rfl

theorem hSpecOf_hIdx24 (g : Nat → Nat → Int) {v k : Nat} (hv1 : 1 ≤ v) (hv3 : v ≤ 3) (hk : k ≤ 9 - v) :
    hSpecOf g (hIdx24 v k) = g v k := by
  rcases (show v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl
  · rw [show hIdx24 1 k = k from rfl, hSpecOf, if_pos (by omega)]
  · rw [show hIdx24 2 k = 9 + k from rfl, hSpecOf, if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  · rw [show hIdx24 3 k = 17 + k from rfl, hSpecOf, if_neg (by omega), if_neg (by omega)]
    congr 1; omega

theorem hIdx24_lt_24 {v k : Nat} (hv1 : 1 ≤ v) (hv3 : v ≤ 3) (hk : k ≤ 9 - v) : hIdx24 v k < 24 := by
  rcases (show v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl
  · rw [show hIdx24 1 k = k from rfl]; omega
  · rw [show hIdx24 2 k = 9 + k from rfl]; omega
  · rw [show hIdx24 3 k = 17 + k from rfl]; omega

theorem hSlotV_hIdx24 {v k : Nat} (hv1 : 1 ≤ v) (hv3 : v ≤ 3) (hk : k ≤ 9 - v) :
    hSlotV (hIdx24 v k) = v := by
  rcases (show v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl
  · rw [show hIdx24 1 k = k from rfl, hSlotV, if_pos (by omega)]
  · rw [show hIdx24 2 k = 9 + k from rfl, hSlotV, if_neg (by omega), if_pos (by omega)]
  · rw [show hIdx24 3 k = 17 + k from rfl, hSlotV, if_neg (by omega), if_neg (by omega)]

theorem hSlotK_hIdx24 {v k : Nat} (hv1 : 1 ≤ v) (hv3 : v ≤ 3) (hk : k ≤ 9 - v) :
    hSlotK (hIdx24 v k) = k := by
  rcases (show v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl
  · rw [show hIdx24 1 k = k from rfl, hSlotK, if_pos (by omega)]
  · rw [show hIdx24 2 k = 9 + k from rfl, hSlotK, if_neg (by omega), if_pos (by omega)]; omega
  · rw [show hIdx24 3 k = 17 + k from rfl, hSlotK, if_neg (by omega), if_neg (by omega)]; omega

def H_LEAF_BOUND (i : Nat) : Nat :=
  9 * 2300 * 2300 ^ hSlotV i * 34500 ^ hSlotK i

def HBoundVK (v k : Nat) : Nat :=
  7 * 8 * 7 * 6 * (9 * 2300 * 2300 ^ v * 34500 ^ k)

def HBound (i : Nat) : Nat := HBoundVK (hSlotV i) (hSlotK i)

theorem HBound_lt_XB_all : ∀ i : Fin 24, HBound i.val < XB := by decide +kernel

theorem HBound_lt_XB : ∀ i < 24, HBound i < XB := fun i hi => HBound_lt_XB_all ⟨i, hi⟩

def jIdx46 (v1 v2 m : Nat) : Nat :=
  match v1, v2 with
  | 1, 1 => m - 2
  | 1, 2 => 9 + (m - 3)
  | 2, 1 => 17 + (m - 3)
  | 1, 3 => 25 + (m - 4)
  | 2, 2 => 32 + (m - 4)
  | _, _ => 39 + (m - 4)

def jSlotV1 (i : Nat) : Nat :=
  if i < 17 then 1 else if i < 25 then 2 else if i < 32 then 1 else if i < 39 then 2 else 3

def jSlotV2 (i : Nat) : Nat :=
  if i < 9 then 1 else if i < 17 then 2 else if i < 25 then 1 else if i < 32 then 3 else if i < 39 then 2 else 1

def jSlotM (i : Nat) : Nat :=
  if i < 9 then i + 2 else if i < 17 then i - 6 else if i < 25 then i - 14
  else if i < 32 then i - 21 else if i < 39 then i - 28 else i - 35

def jSpecOf (g : Nat → Nat → Nat → Int) (i : Nat) : Int :=
  g (jSlotM i) (jSlotV1 i) (jSlotV2 i)

theorem jSpecOf_zero (i : Nat) : jSpecOf (fun _ _ _ => 0) i = 0 := rfl

theorem jSpecOf_add (g1 g2 : Nat → Nat → Nat → Int) (i : Nat) :
    jSpecOf (fun m v1 v2 => g1 m v1 v2 + g2 m v1 v2) i = jSpecOf g1 i + jSpecOf g2 i := rfl

theorem jSpecOf_sub (g1 g2 : Nat → Nat → Nat → Int) (i : Nat) :
    jSpecOf (fun m v1 v2 => g1 m v1 v2 - g2 m v1 v2) i = jSpecOf g1 i - jSpecOf g2 i := rfl

theorem jSpecOf_neg (g : Nat → Nat → Nat → Int) (i : Nat) :
    jSpecOf (fun m v1 v2 => - g m v1 v2) i = - jSpecOf g i := rfl

theorem jSpecOf_smul (c : Int) (g : Nat → Nat → Nat → Int) (i : Nat) :
    jSpecOf (fun m v1 v2 => c * g m v1 v2) i = c * jSpecOf g i := rfl

theorem jSpecOf_list_sum {α : Type} (l : List α) (f : α → Nat → Nat → Nat → Int) (i : Nat) :
    jSpecOf (fun m v1 v2 => (l.map fun x => f x m v1 v2).sum) i =
      (l.map fun x => jSpecOf (f x) i).sum := rfl

theorem jIdx46_lt_46 {v1 v2 m : Nat}
    (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2) (hv : v1 + v2 ≤ 4) (hvm : v1 + v2 ≤ m) (hm10 : m ≤ 10) :
    jIdx46 v1 v2 m < 46 := by
  have hcases : (v1 = 1 ∧ v2 = 1) ∨ (v1 = 1 ∧ v2 = 2) ∨ (v1 = 2 ∧ v2 = 1) ∨
      (v1 = 1 ∧ v2 = 3) ∨ (v1 = 2 ∧ v2 = 2) ∨ (v1 = 3 ∧ v2 = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [jIdx46] <;> omega

theorem jSpecOf_jIdx46 (g : Nat → Nat → Nat → Int) {v1 v2 m : Nat}
    (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2) (hv : v1 + v2 ≤ 4) (hvm : v1 + v2 ≤ m) (hm10 : m ≤ 10) :
    jSpecOf g (jIdx46 v1 v2 m) = g m v1 v2 := by
  have hcases : (v1 = 1 ∧ v2 = 1) ∨ (v1 = 1 ∧ v2 = 2) ∨ (v1 = 2 ∧ v2 = 1) ∨
      (v1 = 1 ∧ v2 = 3) ∨ (v1 = 2 ∧ v2 = 2) ∨ (v1 = 3 ∧ v2 = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (unfold jSpecOf jIdx46 jSlotM jSlotV1 jSlotV2; simp only; congr 1 <;> split_ifs <;> omega)

def convInnerBound (v1 v2 k : Nat) : Nat :=
  ∑ k1 ∈ Finset.range (k + 1), Nat.choose k k1 * (2 * HBoundVK v1 k1 * HBoundVK v2 (k - k1))

def convBound (v1 v2 w : Nat) : Nat :=
  ∑ k ∈ Finset.range (w + 1), Nat.choose w k * (30 * 2300) ^ (w - k) * convInnerBound v1 v2 k

theorem convInnerBound_comm (v1 v2 k : Nat) :
    convInnerBound v1 v2 k = convInnerBound v2 v1 k := by
  unfold convInnerBound
  rw [← Finset.sum_range_reflect _ (k + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hsub : k + 1 - 1 - j = k - j := by omega
  rw [hsub, Nat.choose_symm (by omega), show k - (k - j) = j by omega]
  ring

theorem convBound_comm (v1 v2 w : Nat) : convBound v1 v2 w = convBound v2 v1 w := by
  unfold convBound
  apply Finset.sum_congr rfl
  intro k _
  rw [convInnerBound_comm]

private def convSumInnerRec (v1 v2 k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => convSumInnerRec v1 v2 k n + combT k n * (2 * HBoundVK v1 n * HBoundVK v2 (k - n))

private def convBoundAux (v1 v2 w : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => convBoundAux v1 v2 w n + combT w n * (30 * 2300) ^ (w - n) * convSumInnerRec v1 v2 n (n + 1)

private def convBoundFast (v1 v2 w : Nat) : Nat := convBoundAux v1 v2 w (w + 1)

private theorem convSumInnerRec_eq {v1 v2 k : Nat} (hk : k ≤ 8) :
    ∀ n ≤ k + 1, convSumInnerRec v1 v2 k n =
      ∑ k1 ∈ Finset.range n, Nat.choose k k1 * (2 * HBoundVK v1 k1 * HBoundVK v2 (k - k1))
  | 0, _ => rfl
  | n + 1, hn => by
    rw [convSumInnerRec, Finset.sum_range_succ, convSumInnerRec_eq hk n (by omega), combT_eq_choose hk (by omega)]

private theorem convBoundAux_eq {v1 v2 w : Nat} (hw : w ≤ 8) :
    ∀ n ≤ w + 1, convBoundAux v1 v2 w n =
      ∑ k ∈ Finset.range n, Nat.choose w k * (30 * 2300) ^ (w - k) * convInnerBound v1 v2 k
  | 0, _ => rfl
  | n + 1, hn => by
    rw [convBoundAux, Finset.sum_range_succ, convBoundAux_eq hw n (by omega),
      combT_eq_choose hw (by omega)]
    congr 1; unfold convInnerBound; rw [convSumInnerRec_eq (by omega) (n + 1) le_rfl]

theorem convBound_eq_fast {v1 v2 w : Nat} (hw : w ≤ 8) : convBound v1 v2 w = convBoundFast v1 v2 w :=
  (convBoundAux_eq hw (w + 1) le_rfl).symm

def J_LIMB_BOUND (i : Nat) : Nat :=
  2145 * convBound (jSlotV1 i) (jSlotV2 i) (jSlotM i - jSlotV1 i - jSlotV2 i)

def J_LIMB_BOUND_FAST (i : Nat) : Nat :=
  2145 * convBoundFast (jSlotV1 i) (jSlotV2 i) (jSlotM i - jSlotV1 i - jSlotV2 i)

theorem J_LIMB_BOUND_eq_fast {i : Nat} (hi : i < 46) : J_LIMB_BOUND i = J_LIMB_BOUND_FAST i := by
  unfold J_LIMB_BOUND J_LIMB_BOUND_FAST
  have hw : jSlotM i - jSlotV1 i - jSlotV2 i ≤ 8 := by
    unfold jSlotM jSlotV1 jSlotV2; split_ifs <;> omega
  rw [convBound_eq_fast hw]

private theorem J_LIMB_BOUND_FAST_lt_XB_all : ∀ i : Fin 46, J_LIMB_BOUND_FAST i.val < XB := by decide +kernel

theorem J_LIMB_BOUND_lt_XB : ∀ i < 46, J_LIMB_BOUND i < XB := fun i hi => by
  rw [J_LIMB_BOUND_eq_fast hi]; exact J_LIMB_BOUND_FAST_lt_XB_all ⟨i, hi⟩

def J4_LEAF_BOUND (i : Nat) : Nat :=
  2 * (9 * 2300 * 2300 ^ jSlotV1 i) * (9 * 2300 * 2300 ^ jSlotV2 i) *
    (30 * 2300) ^ (jSlotM i - jSlotV1 i - jSlotV2 i)

private theorem J4_bound_le_all :
    ∀ i : Fin 46, 27885 * J4_LEAF_BOUND i.val ≤ J_LIMB_BOUND_FAST i.val := by decide +kernel

theorem J4_bound_le_J {i : Nat} (hi : i < 46) : 27885 * J4_LEAF_BOUND i ≤ J_LIMB_BOUND i := by
  rw [J_LIMB_BOUND_eq_fast hi]; exact J4_bound_le_all ⟨i, hi⟩

/-! ### 4. Digit-range partition helper over `keptList` -/

theorem countP_le_add_eq (p : Nat → Bool) {k c : Nat} (hc1 : 1 ≤ c) :
    keptList.countP (fun r => p r && decide (digNat r k ≤ c - 1)) +
      keptList.countP (fun r => p r && decide (digNat r k = c)) =
    keptList.countP (fun r => p r && decide (digNat r k ≤ c)) := by
  induction keptList with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons]
    by_cases hpx : p x = true
    · by_cases hlt : digNat x k ≤ c - 1
      · have hle : digNat x k ≤ c := by omega
        have hne : digNat x k ≠ c := by omega
        simp only [hpx, Bool.true_and, decide_eq_true_eq] at *
        (split_ifs; omega)
      · by_cases heq : digNat x k = c
        · have hle : digNat x k ≤ c := by omega
          simp only [hpx, Bool.true_and, decide_eq_true_eq] at *
          (split_ifs; omega)
        · have hnle : ¬ (digNat x k ≤ c) := by omega
          simp only [hpx, Bool.true_and, decide_eq_true_eq] at *
          (split_ifs; omega)
    · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih

theorem digNat_le_cap (r : Fin BGS_N) (k : Fin 6) : digNat r.val k.val ≤ bgsCap k.val := by
  rw [digNat_fin]; exact bgsUnrank_cap r k

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

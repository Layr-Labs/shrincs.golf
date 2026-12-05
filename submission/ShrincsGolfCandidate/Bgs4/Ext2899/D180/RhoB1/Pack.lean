import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Pk320
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalDefs
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalData

/-!
# RHO-B1 · Packed `2^320`-radix polynomial arithmetic & `pqLE` helpers (`9L5`)

Algebraic packing `pack M f = ∑ i ∈ range M, f i * XB^i` avoids carry bounds during the DFS:
linearity (`0`, `+`, `k * ·`, `foldl`) holds unconditionally on `Nat`, and unpacking at `XB = 2^320`
needs only a single top-level `< XB` bound via `PairBound`. No `sorry`, `native_decide`, or `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal
open scoped BigOperators

def XB : Nat := BASE320

theorem XB_eq : XB = BASE320 := rfl

theorem XB_pos : 0 < XB := by unfold XB BASE320; exact Nat.two_pow_pos _

def pack (M : Nat) (f : Nat → Nat) : Nat :=
  ∑ i ∈ Finset.range M, f i * XB ^ i

theorem pack_zero (M : Nat) : pack M (fun _ => 0) = 0 := by
  simp [pack]

theorem pack_add (M : Nat) (f g : Nat → Nat) :
    pack M f + pack M g = pack M (fun i => f i + g i) := by
  simp only [pack, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem pack_smul (M c : Nat) (f : Nat → Nat) :
    c * pack M f = pack M (fun i => c * f i) := by
  simp only [pack, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem pack_sum {α : Type} (s : Finset α) (M : Nat) (f : α → Nat → Nat) :
    (∑ x ∈ s, pack M (f x)) = pack M (fun i => ∑ x ∈ s, f x i) := by
  simp only [pack, Finset.sum_mul]
  exact Finset.sum_comm

theorem pack_congr {M : Nat} {f g : Nat → Nat} (h : ∀ i < M, f i = g i) :
    pack M f = pack M g := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem pk320_eq_pack (ws : List Nat) :
    pk320 ws = pack ws.length (fun i => ws.getD i 0) := by
  induction ws with
  | nil => simp [pk320, pack]
  | cons w ws ih =>
    rw [pk320, ih, List.length_cons]
    conv_rhs => rw [pack, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    change w + XB * pack ws.length (fun i => ws.getD i 0) =
      (∑ k ∈ Finset.range ws.length, ws.getD k 0 * XB ^ (k + 1)) + w
    rw [pack, Finset.mul_sum, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _; rw [pow_succ]; ring

private theorem pack_lt_pow : ∀ (k : Nat) (f : Nat → Nat), (∀ i < k, f i < XB) → pack k f < XB ^ k
  | 0, _, _ => by simp [pack]
  | k + 1, f, hf => by
    rw [pack, Finset.sum_range_succ, pow_succ]
    have ih := pack_lt_pow k f (fun i hi => hf i (by omega))
    have hk := hf k (by omega)
    have hlow : ∑ x ∈ Finset.range k, f x * XB ^ x < XB ^ k := ih
    have hpow : 1 ≤ XB ^ k := Nat.one_le_pow _ _ XB_pos
    have hmul : f k * XB ^ k ≤ (XB - 1) * XB ^ k := Nat.mul_le_mul_right (XB ^ k) (by omega)
    have hxb : 1 ≤ XB := XB_pos
    have heq : (XB ^ k - 1) + (XB - 1) * XB ^ k + 1 = XB ^ k * XB := by zify [hpow, hxb]; ring
    omega

private theorem sum_range_split {M i : Nat} (hi : i < M) (g : Nat → Nat) :
    ∑ j ∈ Finset.range M, g j =
      (∑ j ∈ Finset.range i, g j) + g i + ∑ j ∈ Finset.range (M - (i + 1)), g (i + 1 + j) := by
  have h1 : M = (i + 1) + (M - (i + 1)) := by omega
  conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]

theorem div_mod_pack (M : Nat) (f : Nat → Nat) (hf : ∀ i < M, f i < XB) :
    ∀ i < M, (pack M f / XB ^ i) % XB = f i := by
  intro i hi
  have hsplit : pack M f =
      pack i f + XB ^ i * (f i + XB * ∑ j ∈ Finset.range (M - (i + 1)), f (i + 1 + j) * XB ^ j) := by
    unfold pack
    rw [sum_range_split hi (fun j => f j * XB ^ j)]
    have hs : ∑ j ∈ Finset.range (M - (i + 1)), f (i + 1 + j) * XB ^ (i + 1 + j) =
        XB ^ i * (XB * ∑ j ∈ Finset.range (M - (i + 1)), f (i + 1 + j) * XB ^ j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show i + 1 + j = i + (1 + j) by omega, pow_add, pow_add, pow_one]
      ring
    rw [hs]; ring
  have hlow : pack i f < XB ^ i := pack_lt_pow i f (fun j hj => hf j (by omega))
  have hpi : 0 < XB ^ i := Nat.pow_pos XB_pos
  have hdiv : pack M f / XB ^ i =
      f i + XB * ∑ j ∈ Finset.range (M - (i + 1)), f (i + 1 + j) * XB ^ j := by
    rw [hsplit, add_comm, Nat.mul_add_div hpi, Nat.div_eq_of_lt hlow, add_zero]
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf i hi)]

theorem div_mod_pk320 (ws : List Nat) (hw : ∀ w ∈ ws, w < XB) :
    ∀ i < ws.length, (pk320 ws / XB ^ i) % XB = ws.getD i 0 := by
  rw [pk320_eq_pack]
  apply div_mod_pack ws.length (fun i => ws.getD i 0)
  intro i hi
  have hget : ws.getD i 0 = ws[i] := by simp [List.getD, List.getElem?_eq_getElem hi]
  rw [hget]
  exact hw _ (List.getElem_mem hi)

def unpkAt (i : Nat) (p : Nat × Nat) : Int :=
  (((p.1 / XB ^ i) % XB : Nat) : Int) - (((p.2 / XB ^ i) % XB : Nat) : Int)

def pairAdd (a b : Nat × Nat) : Nat × Nat := (a.1 + b.1, a.2 + b.2)
def pairSwap (a : Nat × Nat) : Nat × Nat := (a.2, a.1)

/-- Packed `Nat × Nat` pair `(pos, neg)` representing `spec : Nat → Int`, with per-limb bound `B`. -/
def PairBound (M : Nat) (p : Nat × Nat) (B : Nat) (spec : Nat → Int) : Prop :=
  ∃ pos neg : Nat → Nat,
    p.1 = pack M pos ∧ p.2 = pack M neg ∧
    (∀ i < M, pos i ≤ B ∧ neg i ≤ B) ∧
    ∀ i < M, (pos i : Int) - (neg i : Int) = spec i

theorem pairBound_zero (M : Nat) : PairBound M (0, 0) 0 (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => 0, (pack_zero M).symm, (pack_zero M).symm,
    fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ _ => rfl⟩

theorem pairBound_mono {M B1 B2 : Nat} {p : Nat × Nat} {s : Nat → Int}
    (hB : B1 ≤ B2) (h : PairBound M p B1 s) : PairBound M p B2 s := by
  rcases h with ⟨pos, neg, hp, hn, hb, hs⟩
  exact ⟨pos, neg, hp, hn, fun i hi => ⟨le_trans (hb i hi).1 hB, le_trans (hb i hi).2 hB⟩, hs⟩

theorem pairBound_add {M B1 B2 : Nat} {p1 p2 : Nat × Nat} {s1 s2 : Nat → Int}
    (h1 : PairBound M p1 B1 s1) (h2 : PairBound M p2 B2 s2) :
    PairBound M (pairAdd p1 p2) (B1 + B2) (fun i => s1 i + s2 i) := by
  rcases h1 with ⟨pos1, neg1, hp1, hn1, hb1, hs1⟩
  rcases h2 with ⟨pos2, neg2, hp2, hn2, hb2, hs2⟩
  refine ⟨fun i => pos1 i + pos2 i, fun i => neg1 i + neg2 i, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · show p1.1 + p2.1 = _; rw [hp1, hp2, pack_add]
  · show p1.2 + p2.2 = _; rw [hn1, hn2, pack_add]
  · exact ⟨Nat.add_le_add (hb1 i hi).1 (hb2 i hi).1, Nat.add_le_add (hb1 i hi).2 (hb2 i hi).2⟩
  · push_cast; linarith [hs1 i hi, hs2 i hi]

theorem pairBound_swap {M B : Nat} {p : Nat × Nat} {s : Nat → Int} (h : PairBound M p B s) :
    PairBound M (pairSwap p) B (fun i => -s i) := by
  rcases h with ⟨pos, neg, hp, hn, hb, hs⟩
  refine ⟨neg, pos, hn, hp, fun i hi => ⟨(hb i hi).2, (hb i hi).1⟩, fun i hi => ?_⟩
  linarith [hs i hi]

theorem pairBound_smul {M c B : Nat} {p : Nat × Nat} {s : Nat → Int} (h : PairBound M p B s) :
    PairBound M (c * p.1, c * p.2) (c * B) (fun i => (c : Int) * s i) := by
  rcases h with ⟨pos, neg, hp, hn, hb, hs⟩
  refine ⟨fun i => c * pos i, fun i => c * neg i, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hp, pack_smul]
  · rw [hn, pack_smul]
  · exact ⟨Nat.mul_le_mul_left c (hb i hi).1, Nat.mul_le_mul_left c (hb i hi).2⟩
  · push_cast; rw [← hs i hi]; ring

theorem pairBound_congr {M B : Nat} {p : Nat × Nat} {s1 s2 : Nat → Int}
    (h : PairBound M p B s1) (heq : ∀ i < M, s1 i = s2 i) : PairBound M p B s2 := by
  rcases h with ⟨pos, neg, hp, hn, hb, hs⟩
  exact ⟨pos, neg, hp, hn, hb, fun i hi => (hs i hi).trans (heq i hi)⟩

theorem pairBound_sum {α : Type} (s : Finset α) (M : Nat)
    (f : α → Nat × Nat) (Bf : α → Nat) (spec : α → Nat → Int)
    (hf : ∀ x ∈ s, PairBound M (f x) (Bf x) (spec x)) :
    PairBound M (∑ x ∈ s, (f x).1, ∑ x ∈ s, (f x).2) (∑ x ∈ s, Bf x) (fun i => ∑ x ∈ s, spec x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pairBound_zero M
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    refine pairBound_congr (pairBound_add ha' hs') (fun i _ => ?_)
    rw [Finset.sum_insert ha]

theorem pairBound_foldl_range {α : Type} {M : Nat} (l : List α) (init : Nat × Nat) (B0 : Nat)
    (s0 : Nat → Int) (step : α → Nat × Nat) (BStep : α → Nat) (sStep : α → Nat → Int)
    (h0 : PairBound M init B0 s0) (hStep : ∀ c ∈ l, PairBound M (step c) (BStep c) (sStep c)) :
    PairBound M (l.foldl (fun acc c => pairAdd acc (step c)) init) (B0 + (l.map BStep).sum)
      (fun i => s0 i + (l.map fun c => sStep c i).sum) := by
  induction l generalizing init B0 s0 with
  | nil => simpa using h0
  | cons c cs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := pairBound_add h0 (hStep c (List.mem_cons_self ..))
    have ih' := ih (pairAdd init (step c)) (B0 + BStep c) (fun i => s0 i + sStep c i) h1
      (fun c' hc' => hStep c' (List.mem_cons_of_mem _ hc'))
    have heq : B0 + BStep c + (cs.map BStep).sum = B0 + (BStep c + (cs.map BStep).sum) := by omega
    rw [← heq]
    exact pairBound_congr ih' (fun i _ => by ring)

theorem unpkAt_of_pairBound {M B : Nat} {p : Nat × Nat} {spec : Nat → Int}
    (h : PairBound M p B spec) (hB : B < XB) :
    ∀ i < M, unpkAt i p = spec i := by
  rcases h with ⟨pos, neg, hp, hn, hb, hs⟩
  intro i hi
  have hpos : ∀ j < M, pos j < XB := fun j hj => lt_of_le_of_lt (hb j hj).1 hB
  have hneg : ∀ j < M, neg j < XB := fun j hj => lt_of_le_of_lt (hb j hj).2 hB
  unfold unpkAt
  rw [hp, hn, div_mod_pack M pos hpos i hi, div_mod_pack M neg hneg i hi]
  exact hs i hi

theorem spec_eq_pk320_of_pairBound {M B : Nat} {p : Nat × Nat} {spec : Nat → Int}
    {wPos wNeg : List Nat}
    (hBound : PairBound M p B spec) (hB : B < XB)
    (hpEq : p = (pk320 wPos, pk320 wNeg))
    (hPosLen : wPos.length = M) (hNegLen : wNeg.length = M)
    (hPosLt : wPos.all (· < BASE320) = true)
    (hNegLt : wNeg.all (· < BASE320) = true) :
    ∀ i < M, spec i = (wPos.getD i 0 : Int) - (wNeg.getD i 0 : Int) := by
  have hwPos : ∀ w ∈ wPos, w < XB := fun w hw =>
    of_decide_eq_true (List.all_eq_true.mp hPosLt w hw)
  have hwNeg : ∀ w ∈ wNeg, w < XB := fun w hw =>
    of_decide_eq_true (List.all_eq_true.mp hNegLt w hw)
  intro i hi
  have hu := unpkAt_of_pairBound hBound hB i hi
  rw [hpEq] at hu
  change (((pk320 wPos / XB ^ i) % XB : Nat) : Int) -
      (((pk320 wNeg / XB ^ i) % XB : Nat) : Int) = spec i at hu
  rw [div_mod_pk320 wPos hwPos i (hPosLen ▸ hi), div_mod_pk320 wNeg hwNeg i (hNegLen ▸ hi)] at hu
  exact hu.symm

theorem bitsOf_congr {α : Type} (l : List α) {p q : α → Bool} (h : ∀ r ∈ l, p r = q r) :
    bitsOf l p = bitsOf l q := by
  unfold bitsOf; congr 1; exact List.map_congr_left fun r hr => by rw [h r hr]

theorem pop_bitsOf_mono (l : List Nat) (p q : Nat → Bool) (hl : l.length ≤ 2300)
    (hpq : ∀ r ∈ l, p r = true → q r = true) :
    pop (bitsOf l p) ≤ pop (bitsOf l q) := by
  have h14 : l.length < 16383 := by omega
  rw [pop_bitsOf l p h14, pop_bitsOf l q h14]
  induction l with
  | nil => simp
  | cons a t ih =>
    have ih' := ih (by simp at hl; omega) (fun r hr h => hpq r (List.mem_cons_of_mem _ hr) h)
    have ha := hpq a (List.mem_cons_self ..)
    simp only [List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem pop_keptList_le (p : Nat → Bool) : pop (bitsOf keptList p) ≤ BGS_NK := by
  rw [pop_bitsOf keptList p (by rw [keptList_length]; decide)]
  calc keptList.countP p ≤ keptList.length := List.countP_le_length
    _ = BGS_NK := keptList_length

/-! ### `pqLE` bitmask (`digNat r k ≤ c`) reusing `BgsLocalData.pqLit` -/

def pqLE (pq : List (List (Nat × Nat))) (ones k c : Nat) : Nat :=
  if c < bgsCap k then pqP pq k (c + 1) else ones

theorem digNat_le_bgsCap_of_kept {r : Nat} (hr : r ∈ keptList) {k : Nat} (hk : k < 6) :
    digNat r k ≤ bgsCap k := by
  have hrN : r < BGS_N := by
    unfold keptList at hr
    simp only [List.mem_filter, List.mem_range] at hr
    exact hr.1
  rw [digNat_fin ⟨r, hrN⟩ ⟨k, hk⟩]
  exact bgsUnrank_cap ⟨r, hrN⟩ ⟨k, hk⟩

theorem pqLE_mkPQ {tb : BTab} (hv : tb.Valid) {k c : Nat} (hk : k < 6) (hc : c ≤ bgsCap k) :
    pqLE (mkPQ tb) tb.ones k c = bitsOf keptList (fun r => decide (digNat r k ≤ c)) := by
  unfold pqLE
  split_ifs with hlt
  · rw [pqP_mkPQ hv hk (by omega) (by omega)]
    apply bitsOf_congr; intro r _
    simp only [decide_eq_decide]; omega
  · have hce : c = bgsCap k := by omega
    subst hce
    rw [hv.1]
    apply bitsOf_congr; intro r hr
    simp only [true_eq_decide_iff]
    exact digNat_le_bgsCap_of_kept hr hk

theorem pqLE_pqLit {k c : Nat} (hk : k < 6) (hc : c ≤ bgsCap k) :
    pqLE pqLit tbLit.ones k c = bitsOf keptList (fun r => decide (digNat r k ≤ c)) :=
  pqLE_mkPQ tbLit_valid hk hc

theorem keptList_length_le : keptList.length ≤ 2300 :=
  keptList_length.le

theorem sum_powerset_neg_one {α : Type} [DecidableEq α] (B : Finset α) :
    ∑ J ∈ B.powerset, (-1 : Int) ^ J.card = if B = ∅ then 1 else 0 := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    have hdisj : Disjoint B.powerset (B.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs2
      exact ha (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self a t))
    rw [Finset.powerset_insert, Finset.sum_union hdisj]
    have hmap : ∑ J ∈ B.powerset.image (insert a), (-1 : Int) ^ J.card =
        - ∑ J ∈ B.powerset, (-1 : Int) ^ J.card := by
      rw [Finset.sum_image]
      · rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        rw [Finset.card_insert_of_notMem hax, pow_succ]; ring
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        have her := congrArg (fun s => Finset.erase s a) hxy
        rwa [Finset.erase_insert hax, Finset.erase_insert hay] at her
    rw [hmap, add_neg_cancel, if_neg (Finset.insert_ne_empty a B)]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

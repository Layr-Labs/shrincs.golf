import ShrincsGolf
import ShrincsGolfCandidate.V3.Digits
import ShrincsGolfCandidate.V3.BgsCode
import ShrincsGolfCandidate.V3.Requests
import ShrincsGolfCandidate.V3.CounterWire

/-!
# V3 Functional Specification (`S = 2,932 B`, Alternating 128/129-bit BGS-CC + 4-Layer WOTS+C, `N3 = 419 PART`)

Pure deterministic specification (`v3KeygenF`, `v3SignStructF`, `v3VerifyStructF`),
exact 2,938-byte long wire bijection (`Sig ≃ Bytes 2938`), compression budget bound function
(`signCompBoundF`), and deterministic correctness (`v3_correct_det`).
-/

namespace ShrincsGolfCandidate.V3.Spec

open ShrincsGolf OracleComp BigOperators
open ShrincsGolfCandidate.V3.Digits ShrincsGolfCandidate.V3.BgsCode ShrincsGolfCandidate.V3.Requests

/-! ### Alternating Wide-Bit Packing (`packWideBits` / `unpackWideBit`) -/

/-- Number of wide slots strictly before slot `i`. -/
def wideRank {n : Nat} (isWide : Fin n → Bool) (i : Fin n) : Nat :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < i.val), if isWide k then 1 else 0

/-- Total number of wide slots across `Fin n`. -/
def wideTotal {n : Nat} (isWide : Fin n → Bool) : Nat :=
  ∑ k : Fin n, if isWide k then 1 else 0

/-- Pack the top bits of wide slots densely into a `BitVec cap` in ascending slot order. -/
def packWideBits {n : Nat} (cap : Nat) (isWide : Fin n → Bool) (bits : Fin n → BitVec 1) : BitVec cap :=
  BitVec.ofNat cap (∑ i : Fin n, if isWide i then (bits i).toNat * 2 ^ wideRank isWide i else 0)

/-- Unpack slot `i`'s top bit from a densely packed `BitVec cap` (narrow slots always yield `0#1`). -/
def unpackWideBit {n cap : Nat} (isWide : Fin n → Bool) (packed : BitVec cap) (i : Fin n) : BitVec 1 :=
  if isWide i then packed.extractLsb' (wideRank isWide i) 1 else 0#1

private theorem wideRank_lt_of_wide {n : Nat} (isWide : Fin n → Bool) (i : Fin n) (hw : isWide i = true) :
    wideRank isWide i < wideTotal isWide := by
  unfold wideRank wideTotal
  have hsub : (Finset.univ.filter (fun k : Fin n => k.val < i.val)) ∪ {i} ⊆ Finset.univ :=
    Finset.subset_univ _
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin n => k.val < i.val)) {i} := by
    simp [Finset.disjoint_singleton_right]
  have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin n => if isWide k then 1 else 0) hsub
  rw [Finset.sum_union hdisj, Finset.sum_singleton, hw, if_pos rfl] at hle
  omega

private theorem wideRank_lt_of_lt {n : Nat} (isWide : Fin n → Bool) {a b : Fin n}
    (hab : a.val < b.val) (ha : isWide a = true) :
    wideRank isWide a < wideRank isWide b := by
  unfold wideRank
  have hsub : (Finset.univ.filter (fun k : Fin n => k.val < a.val)) ∪ {a} ⊆
      Finset.univ.filter (fun k : Fin n => k.val < b.val) := by
    intro k hk
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hk ⊢
    rcases hk with hlt | rfl <;> omega
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin n => k.val < a.val)) {a} := by
    simp [Finset.disjoint_singleton_right]
  have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin n => if isWide k then 1 else 0) hsub
  rw [Finset.sum_union hdisj, Finset.sum_singleton, ha, if_pos rfl] at hle
  omega

private theorem wideRank_surj {n : Nat} (isWide : Fin n → Bool) :
    ∀ r < wideTotal isWide, ∃ i : Fin n, isWide i = true ∧ wideRank isWide i = r := by
  induction n with
  | zero =>
    intro r hr
    simp [wideTotal] at hr
  | succ n ih =>
    intro r hr
    let f' : Fin n → Bool := fun k => isWide k.castSucc
    have htot : wideTotal isWide = wideTotal f' + (if isWide (Fin.last n) then 1 else 0) := by
      unfold wideTotal f'
      rw [Fin.sum_univ_castSucc]
    have hrank_cast (k : Fin n) : wideRank isWide k.castSucc = wideRank f' k := by
      unfold wideRank f'
      refine Finset.sum_bij (fun x hx => ⟨x.val, by
        have := (Finset.mem_filter.mp hx).2; have := k.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨y.castSucc, by simp [hy], Fin.ext rfl⟩
      · intro x _; rfl
    by_cases hlt : r < wideTotal f'
    · obtain ⟨k, hk1, hk2⟩ := ih f' r hlt
      exact ⟨k.castSucc, hk1, (hrank_cast k).trans hk2⟩
    · have hlast : isWide (Fin.last n) = true := by
        cases h : isWide (Fin.last n)
        · rw [h] at htot; simp at htot; omega
        · rfl
      have hreq : r = wideTotal f' := by rw [hlast] at htot; simp at htot; omega
      refine ⟨Fin.last n, hlast, ?_⟩
      rw [hreq]
      unfold wideRank wideTotal f'
      refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
      · intro y _
        exact ⟨y.castSucc, by simp [Fin.last, y.isLt], Fin.ext rfl⟩
      · intro _ _; rfl

private theorem packWideSum_eq {n : Nat} (isWide : Fin n → Bool) (bits : Fin n → BitVec 1) :
    (∑ i : Fin n, if isWide i then (bits i).toNat * 2 ^ wideRank isWide i else 0) =
    ∑ r : Fin (wideTotal isWide),
      (if h : ∃ i : Fin n, isWide i = true ∧ wideRank isWide i = r.val then
        (bits (Classical.choose h)).toNat * 2 ^ r.val else 0) := by
  have hfilt :
      (∑ i : Fin n, if isWide i then (bits i).toNat * 2 ^ wideRank isWide i else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => isWide i = true),
        (bits i).toNat * 2 ^ wideRank isWide i := by
    rw [Finset.sum_filter]
  rw [hfilt]
  refine Finset.sum_bij (fun i hi => ⟨wideRank isWide i, wideRank_lt_of_wide isWide i (Finset.mem_filter.mp hi).2⟩)
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb heq
    have hwa := (Finset.mem_filter.mp ha).2
    have hwb := (Finset.mem_filter.mp hb).2
    have hr : wideRank isWide a = wideRank isWide b := congrArg Fin.val heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact absurd hr (ne_of_lt (wideRank_lt_of_lt isWide hlt hwa))
    · exact absurd hr (ne_of_gt (wideRank_lt_of_lt isWide hgt hwb))
  · intro r _
    obtain ⟨i, hwi, hri⟩ := wideRank_surj isWide r.val r.isLt
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩, Fin.ext hri⟩
  · intro i hi
    have hwi := (Finset.mem_filter.mp hi).2
    have hex : ∃ j : Fin n, isWide j = true ∧ wideRank isWide j = wideRank isWide i := ⟨i, hwi, rfl⟩
    rw [dif_pos hex]
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = i := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact absurd hspec.2 (ne_of_lt (wideRank_lt_of_lt isWide hlt hspec.1))
      · exact absurd hspec.2 (ne_of_gt (wideRank_lt_of_lt isWide hgt hwi))
    rw [heq]

private theorem sum_bit1_lt (k : Nat) (f : Fin k → Nat) (hf : ∀ i, f i < 2) :
    (∑ i : Fin k, f i * 2 ^ i.val) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 : f (Fin.last k) ≤ 1 := Nat.lt_succ_iff.mp (hf (Fin.last k))
    have h3 : f (Fin.last k) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ h2
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

theorem packWideSum_lt {n : Nat} (isWide : Fin n → Bool) (bits : Fin n → BitVec 1) :
    (∑ i : Fin n, if isWide i then (bits i).toNat * 2 ^ wideRank isWide i else 0) <
    2 ^ wideTotal isWide := by
  rw [packWideSum_eq]
  have hle :
      (∑ r : Fin (wideTotal isWide),
        if h : ∃ i : Fin n, isWide i = true ∧ wideRank isWide i = r.val then
          (bits (Classical.choose h)).toNat * 2 ^ r.val else 0) =
      ∑ r : Fin (wideTotal isWide),
        (if h : ∃ i : Fin n, isWide i = true ∧ wideRank isWide i = r.val then
          (bits (Classical.choose h)).toNat else 0) * 2 ^ r.val := by
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [hle]
  refine sum_bit1_lt (wideTotal isWide) _ fun r => ?_
  split_ifs
  · exact (bits _).isLt
  · decide

theorem packWideBits_toNat {n cap : Nat} (isWide : Fin n → Bool) (bits : Fin n → BitVec 1)
    (hcap : wideTotal isWide ≤ cap) :
    (packWideBits cap isWide bits).toNat =
    ∑ i : Fin n, if isWide i then (bits i).toNat * 2 ^ wideRank isWide i else 0 := by
  unfold packWideBits
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (packWideSum_lt isWide bits)
    (Nat.pow_le_pow_right (by decide) hcap))

theorem packWideBits_lt {n cap : Nat} (isWide : Fin n → Bool) (bits : Fin n → BitVec 1)
    (hcap : wideTotal isWide ≤ cap) :
    (packWideBits cap isWide bits).toNat < 2 ^ wideTotal isWide := by
  rw [packWideBits_toNat isWide bits hcap]
  exact packWideSum_lt isWide bits

private theorem bit_of_sum_bit1 (k : Nat) (f : Fin k → Nat) (hf : ∀ i, f i < 2) (j : Fin k) :
    ((∑ i : Fin k, f i * 2 ^ i.val) / 2 ^ j.val) % 2 = f j := by
  have hsplit :
      (∑ i : Fin k, f i * 2 ^ i.val) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), f i * 2 ^ i.val) +
      f j * 2 ^ j.val +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), f i * 2 ^ i.val) := by
    have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin k => i.val < j.val)) {j} := by
      simp [Finset.disjoint_singleton_right]
    have hdisj2 : Disjoint ((Finset.univ.filter (fun i : Fin k => i.val < j.val)) ∪ {j})
        (Finset.univ.filter (fun i : Fin k => j.val < i.val)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx1 hx2
      rcases hx1 with hlt' | rfl <;> omega
    have hunion :
        ((Finset.univ.filter (fun i : Fin k => i.val < j.val)) ∪ {j}) ∪
        (Finset.univ.filter (fun i : Fin k => j.val < i.val)) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy x.val j.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hlow :
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), f i * 2 ^ i.val) <
      2 ^ j.val := by
    have hbij :
        (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), f i * 2 ^ i.val) =
        ∑ i : Fin j.val, f ⟨i.val, by omega⟩ * 2 ^ i.val := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin j.val => x.val) h)
      · intro i _
        exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    exact sum_bit1_lt j.val (fun i => f ⟨i.val, by omega⟩) (fun i => hf _)
  have hhigh :
      ∃ q, (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), f i * 2 ^ i.val) =
        q * 2 ^ (j.val + 1) := by
    refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val),
      f i * 2 ^ (i.val - (j.val + 1)), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : j.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [mul_assoc, ← pow_add]
    congr 2; omega
  obtain ⟨q, hq⟩ := hhigh
  rw [hsplit, hq]
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), f i * 2 ^ i.val
  have hpow1 : 2 ^ (j.val + 1) = 2 * 2 ^ j.val := by rw [pow_succ, mul_comm]
  rw [hpow1]
  have hrew : lo + f j * 2 ^ j.val + q * (2 * 2 ^ j.val) =
      lo + (f j + q * 2) * 2 ^ j.val := by ring
  rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf j)]

theorem unpackWideBit_packWideBits {n cap : Nat} (isWide : Fin n → Bool) (bits : Fin n → BitVec 1)
    (hcap : wideTotal isWide ≤ cap) (i : Fin n) (hw : isWide i = true) :
    unpackWideBit isWide (packWideBits cap isWide bits) i = bits i := by
  unfold unpackWideBit
  rw [if_pos hw]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, packWideBits_toNat isWide bits hcap, Nat.shiftRight_eq_div_pow,
    pow_one, packWideSum_eq]
  have hrew :
      (∑ r : Fin (wideTotal isWide),
        if h : ∃ j : Fin n, isWide j = true ∧ wideRank isWide j = r.val then
          (bits (Classical.choose h)).toNat * 2 ^ r.val else 0) =
      ∑ r : Fin (wideTotal isWide),
        (if h : ∃ j : Fin n, isWide j = true ∧ wideRank isWide j = r.val then
          (bits (Classical.choose h)).toNat else 0) * 2 ^ r.val := by
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  rw [hrew]
  let r0 : Fin (wideTotal isWide) := ⟨wideRank isWide i, wideRank_lt_of_wide isWide i hw⟩
  have hb := bit_of_sum_bit1 (wideTotal isWide)
    (fun r => if h : ∃ j : Fin n, isWide j = true ∧ wideRank isWide j = r.val then
      (bits (Classical.choose h)).toNat else 0)
    (fun r => by split_ifs; exact (bits _).isLt; decide) r0
  change ((∑ r : Fin (wideTotal isWide), _) / 2 ^ r0.val) % 2 = (bits i).toNat
  rw [hb]
  have hex : ∃ j : Fin n, isWide j = true ∧ wideRank isWide j = r0.val := ⟨i, hw, rfl⟩
  rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = i := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact absurd hspec.2 (ne_of_lt (wideRank_lt_of_lt isWide hlt hspec.1))
    · exact absurd hspec.2 (ne_of_gt (wideRank_lt_of_lt isWide hgt hw))
  rw [heq]

theorem packed_eq_of_unpacked_eq {n cap : Nat} (isWide : Fin n → Bool) (p₁ p₂ : BitVec cap)
    (h1 : p₁.toNat < 2 ^ wideTotal isWide) (h2 : p₂.toNat < 2 ^ wideTotal isWide)
    (heq : ∀ i : Fin n, isWide i = true → unpackWideBit isWide p₁ i = unpackWideBit isWide p₂ i) :
    p₁ = p₂ := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  by_cases hlt : r < wideTotal isWide
  · obtain ⟨i, hwi, hri⟩ := wideRank_surj isWide r hlt
    have hbit := congrArg (fun v : BitVec 1 => v.getLsbD 0) (heq i hwi)
    unfold unpackWideBit at hbit
    rw [if_pos hwi, if_pos hwi, hri] at hbit
    simpa only [BitVec.getLsbD_extractLsb', Nat.zero_lt_one, decide_true, Bool.true_and,
      Nat.add_zero] using hbit
  · have hb1 : p₁.getLsbD r = false := by
      rw [BitVec.getLsbD_eq_getElem hr, BitVec.getElem_eq_testBit_toNat, Nat.testBit,
        Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega)))]
      rfl
    have hb2 : p₂.getLsbD r = false := by
      rw [BitVec.getLsbD_eq_getElem hr, BitVec.getElem_eq_testBit_toNat, Nat.testBit,
        Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega)))]
      rfl
    rw [hb1, hb2]

/-! ### Exact 2,938-byte Long Signature Structure & Bijection (`Sig ≃ Bytes 2938`) -/

/-- One `L = 6` BGS-CC round signature (rounds `0..6`): 7 128-bit nodes + 5 packed wide top bits. -/
structure BgsRound6Sig where
  guard : Node
  edges : Fin 6 → Node
  hi    : BitVec 5
  deriving DecidableEq

/-- Round 7 (`L = 5`) BGS-CC signature: 6 128-bit nodes + 4 packed wide top bits. -/
structure BgsRound5Sig where
  guard : Node
  edges : Fin 5 → Node
  hi    : BitVec 4
  deriving DecidableEq

/-- One hypertree layer signature (layer `l ∈ Fin 4`): 128-bit WOTS + auth + packed wide bits + 25b counter. -/
structure HtLayerSig (l : Fin 4) where
  wots : Fin (htL l) → Node
  auth : Fin (htH l) → Node
  hi   : BitVec (htMaxOdd l)
  ctr  : BitVec (htCtrBits l)
  deriving DecidableEq

/-- Structured representation of a 2,938-byte long V3 signature (`182` 16B nodes + `82` wide bits + `126` ctr bits). -/
structure Sig where
  rand   : Node
  uPath  : Fin 4 → Node
  bgs6   : Fin 7 → BgsRound6Sig
  bgs7   : BgsRound5Sig
  ht     : (l : Fin 4) → HtLayerSig l
  ctrFts : BitVec 26
  deriving DecidableEq

/-- Extract 16-byte `Node` from `BitVec 23296` (2,912-byte node prefix) at byte offset `byteOff`. -/
def nodeOfPrefix (b : BitVec 23296) (byteOff : Nat) : Node :=
  (b.extractLsb' (8 * byteOff) 64, b.extractLsb' (8 * (byteOff + 8)) 64)

/-- Low 128-bit node `nodeIdx` (`0..181`) of the 2,912-byte node prefix of a V3 signature. -/
def sigNode (s : Sig) (nodeIdx : Fin 182) : Node :=
  if nodeIdx.val = 0 then s.rand
  else if h1 : nodeIdx.val < 5 then s.uPath ⟨nodeIdx.val - 1, by omega⟩
  else if h2 : nodeIdx.val < 54 then
    let bIdx := nodeIdx.val - 5
    let ri : Fin 7 := ⟨bIdx / 7, by omega⟩
    let slot := bIdx % 7
    if slot = 0 then (s.bgs6 ri).guard
    else (s.bgs6 ri).edges ⟨slot - 1, by omega⟩
  else if h2b : nodeIdx.val < 60 then
    let slot := nodeIdx.val - 54
    if slot = 0 then s.bgs7.guard
    else s.bgs7.edges ⟨slot - 1, by omega⟩
  else if h3 : nodeIdx.val < 90 then
    let j := nodeIdx.val - 60
    if hj : j < 21 then (s.ht ⟨0, by decide⟩).wots ⟨j, hj⟩
    else (s.ht ⟨0, by decide⟩).auth ⟨j - 21, by simp [htH]; omega⟩
  else if h4 : nodeIdx.val < 122 then
    let j := nodeIdx.val - 90
    if hj : j < 22 then (s.ht ⟨1, by decide⟩).wots ⟨j, hj⟩
    else (s.ht ⟨1, by decide⟩).auth ⟨j - 22, by simp [htH]; omega⟩
  else if h5 : nodeIdx.val < 151 then
    let j := nodeIdx.val - 122
    if hj : j < 20 then (s.ht ⟨2, by decide⟩).wots ⟨j, hj⟩
    else (s.ht ⟨2, by decide⟩).auth ⟨j - 20, by simp [htH]; omega⟩
  else
    let j := nodeIdx.val - 151
    if hj : j < 22 then (s.ht ⟨3, by decide⟩).wots ⟨j, hj⟩
    else (s.ht ⟨3, by decide⟩).auth ⟨j - 22, by simp [htH]; omega⟩

/-- Word `i` (`0..363`) of the 2,912-byte node prefix. -/
def sigWord (s : Sig) (i : Fin 364) : BitVec 64 :=
  let nd := sigNode s ⟨i.val / 2, by omega⟩
  if i.val % 2 = 1 then nd.2 else nd.1

/-- Packed 39-bit BGS wide-bit field: `bgs6[0](5) .. bgs6[6](5)` at bits `0..34`, `bgs7(4)` at bits `35..38`. -/
def sigFtsTop (s : Sig) : BitVec 39 :=
  (s.bgs7.hi ++ ((s.bgs6 6).hi ++ ((s.bgs6 5).hi ++ ((s.bgs6 4).hi ++
    ((s.bgs6 3).hi ++ ((s.bgs6 2).hi ++ ((s.bgs6 1).hi ++ (s.bgs6 0).hi))))))).cast (by decide)

/-- Packed WOTS wide-bit field for layer `l` (`11, 11, 10, 11` bits). -/
def sigWotsTop (s : Sig) (l : Fin 4) : BitVec (htMaxOdd l) :=
  (s.ht l).hi

/-- Payload component of `Sig` (`nodes : 23296`, `w02 : 21`, `w13 : 22`, `bgs : 39`). -/
def sigPayload (s : Sig) : CounterWire.Payload :=
  { nodes := Requests.packWords 364 (sigWord s)
    w02   := BitVec.cast (by decide : 10 + 11 = 21)
               (BitVec.cast (by decide : htMaxOdd 2 = 10) (sigWotsTop s 2) ++
                BitVec.cast (by decide : htMaxOdd 0 = 11) (sigWotsTop s 0))
    w13   := BitVec.cast (by decide : 11 + 11 = 22)
               (BitVec.cast (by decide : htMaxOdd 3 = 11) (sigWotsTop s 3) ++
                BitVec.cast (by decide : htMaxOdd 1 = 11) (sigWotsTop s 1))
    bgs   := sigFtsTop s }

/-- Raw counter component of `Sig` (`fts : 26`, `ht0..3 : 25`). -/
def sigRaw (s : Sig) : CounterWire.Raw :=
  { fts := s.ctrFts
    ht0 := (s.ht 0).ctr.cast (by decide)
    ht1 := (s.ht 1).ctr.cast (by decide)
    ht2 := (s.ht 2).ctr.cast (by decide)
    ht3 := (s.ht 3).ctr.cast (by decide) }

/-- Encode `Sig` to the 2,938-byte long wire via `CounterWire.writeLong`. -/
def encodeSigLong (s : Sig) : Bytes 2938 :=
  CounterWire.writeLong (sigPayload s) (sigRaw s)

/-- Decode a 2,938-byte long wire to `Sig` via `CounterWire.readLong`. -/
def decodeSigLong (b : Bytes 2938) : Sig :=
  let (p, c) := CounterWire.readLong b
  let nodes := p.nodes
  let w0 : BitVec 11 := p.w02.extractLsb' 0 11
  let w2 : BitVec 10 := p.w02.extractLsb' 11 10
  let w1 : BitVec 11 := p.w13.extractLsb' 0 11
  let w3 : BitVec 11 := p.w13.extractLsb' 11 11
  { rand := nodeOfPrefix nodes 0
    uPath := fun k => nodeOfPrefix nodes (16 + 16 * k.val)
    bgs6 := fun ri =>
      let base := 80 + 112 * ri.val
      { guard := nodeOfPrefix nodes base
        edges := fun j => nodeOfPrefix nodes (base + 16 + 16 * j.val)
        hi    := p.bgs.extractLsb' (5 * ri.val) 5 }
    bgs7 :=
      { guard := nodeOfPrefix nodes 864
        edges := fun j => nodeOfPrefix nodes (864 + 16 + 16 * j.val)
        hi    := p.bgs.extractLsb' 35 4 }
    ht := fun l =>
      let base := htSigOff l
      { wots := fun c => nodeOfPrefix nodes (base + 16 * c.val)
        auth := fun k => nodeOfPrefix nodes (base + 16 * htL l + 16 * k.val)
        hi   := match l with
          | ⟨0, _⟩ => w0
          | ⟨1, _⟩ => w1
          | ⟨2, _⟩ => w2
          | ⟨3, _⟩ => w3
        ctr  := match l with
          | ⟨0, _⟩ => c.ht0
          | ⟨1, _⟩ => c.ht1
          | ⟨2, _⟩ => c.ht2
          | ⟨3, _⟩ => c.ht3 }
    ctrFts := c.fts }

section WireBijection
set_option maxRecDepth 8192
attribute [local irreducible] CounterWire.readLong CounterWire.writeLong Requests.packWords

private theorem bv_append_lt {n m : Nat} (a : BitVec n) (b : BitVec m) {i : Nat} (h : i < m) :
    (a ++ b).getLsbD i = b.getLsbD i := by
  rw [BitVec.getLsbD_append, if_pos h]

private theorem bv_append_ge {n m : Nat} (a : BitVec n) (b : BitVec m) {i : Nat} (h : ¬ i < m) :
    (a ++ b).getLsbD i = a.getLsbD (i - m) := by
  rw [BitVec.getLsbD_append, if_neg h]

private theorem nodeOfPrefix_packWords (s : Sig) (k : Fin 182) :
    nodeOfPrefix (Requests.packWords 364 (sigWord s)) (16 * k.val) = sigNode s k := by
  unfold nodeOfPrefix
  have h1 : 8 * (16 * k.val) = 64 * (2 * k.val) := by omega
  have h2 : 8 * (16 * k.val + 8) = 64 * (2 * k.val + 1) := by omega
  rw [h1, h2]
  have hw1 := Requests.unpackWord_packWords (sigWord s) ⟨2 * k.val, by omega⟩
  have hw2 := Requests.unpackWord_packWords (sigWord s) ⟨2 * k.val + 1, by omega⟩
  unfold Requests.unpackWord at hw1 hw2
  rw [hw1, hw2]
  unfold sigWord
  have hmod1 : (2 * k.val) % 2 = 0 := by omega
  have hmod2 : (2 * k.val + 1) % 2 = 1 := by omega
  simp only [hmod1, hmod2, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
  rw [show (⟨(2 * k.val) / 2, by omega⟩ : Fin 182) = k from Fin.ext (by dsimp; omega),
      show (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 182) = k from Fin.ext (by dsimp; omega)]

private theorem extract_sigFtsTop_bgs6 (s : Sig) (ri : Fin 7) :
    (sigFtsTop s).extractLsb' (5 * ri.val) 5 = (s.bgs6 ri).hi := by
  fin_cases ri
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((sigFtsTop s).extractLsb' (5 * 0) 5).getLsbD i = (s.bgs6 0).hi.getLsbD i
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, sigFtsTop, BitVec.getLsbD_cast,
        bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega),
        bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega),
        bv_append_lt _ _ (by omega), show 5 * 0 + i = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((sigFtsTop s).extractLsb' (5 * 1) 5).getLsbD i = (s.bgs6 1).hi.getLsbD i
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, sigFtsTop, BitVec.getLsbD_cast,
        bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega),
        bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega),
        bv_append_ge _ _ (by omega), show 5 * 1 + i - 5 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((sigFtsTop s).extractLsb' (5 * 2) 5).getLsbD i = (s.bgs6 2).hi.getLsbD i
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, sigFtsTop, BitVec.getLsbD_cast,
        bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega),
        bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega), bv_append_ge _ _ (by omega),
        show 5 * 2 + i - (5 + 5) = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((sigFtsTop s).extractLsb' (5 * 3) 5).getLsbD i = (s.bgs6 3).hi.getLsbD i
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, sigFtsTop, BitVec.getLsbD_cast,
        bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega),
        bv_append_lt _ _ (by omega), bv_append_ge _ _ (by omega),
        show 5 * 3 + i - (5 + (5 + 5)) = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((sigFtsTop s).extractLsb' (5 * 4) 5).getLsbD i = (s.bgs6 4).hi.getLsbD i
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, sigFtsTop, BitVec.getLsbD_cast,
        bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega),
        bv_append_ge _ _ (by omega), show 5 * 4 + i - (5 + (5 + (5 + 5))) = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((sigFtsTop s).extractLsb' (5 * 5) 5).getLsbD i = (s.bgs6 5).hi.getLsbD i
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, sigFtsTop, BitVec.getLsbD_cast,
        bv_append_lt _ _ (by omega), bv_append_lt _ _ (by omega), bv_append_ge _ _ (by omega),
        show 5 * 5 + i - (5 + (5 + (5 + (5 + 5)))) = i by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((sigFtsTop s).extractLsb' (5 * 6) 5).getLsbD i = (s.bgs6 6).hi.getLsbD i
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, sigFtsTop, BitVec.getLsbD_cast,
        bv_append_lt _ _ (by omega), bv_append_ge _ _ (by omega),
        show 5 * 6 + i - (5 + (5 + (5 + (5 + (5 + 5))))) = i by omega]

private theorem extract_sigFtsTop_bgs7 (s : Sig) :
    (sigFtsTop s).extractLsb' 35 4 = s.bgs7.hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, sigFtsTop, BitVec.getLsbD_cast,
      bv_append_ge _ _ (by omega), show 35 + i - (5 + (5 + (5 + (5 + (5 + (5 + 5)))))) = i by omega]

private theorem extract_w02_0 (s : Sig) :
    (sigPayload s).w02.extractLsb' 0 11 = BitVec.cast (by decide : htMaxOdd 0 = 11) (s.ht 0).hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [sigPayload, sigWotsTop, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    Nat.zero_add, BitVec.getLsbD_cast, BitVec.getLsbD_append, ↓reduceIte]

private theorem extract_w02_2 (s : Sig) :
    (sigPayload s).w02.extractLsb' 11 10 = BitVec.cast (by decide : htMaxOdd 2 = 10) (s.ht 2).hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [sigPayload, sigWotsTop, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_cast, BitVec.getLsbD_append, show ¬ (11 + i < 11) by omega,
    ↓reduceIte, Nat.add_sub_cancel_left]

private theorem extract_w13_1 (s : Sig) :
    (sigPayload s).w13.extractLsb' 0 11 = BitVec.cast (by decide : htMaxOdd 1 = 11) (s.ht 1).hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [sigPayload, sigWotsTop, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    Nat.zero_add, BitVec.getLsbD_cast, BitVec.getLsbD_append, ↓reduceIte]

private theorem extract_w13_3 (s : Sig) :
    (sigPayload s).w13.extractLsb' 11 11 = BitVec.cast (by decide : htMaxOdd 3 = 11) (s.ht 3).hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [sigPayload, sigWotsTop, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_cast, BitVec.getLsbD_append, show ¬ (11 + i < 11) by omega,
    ↓reduceIte, Nat.add_sub_cancel_left]

private theorem bgsRound6Sig_eq {a b : BgsRound6Sig}
    (h1 : a.guard = b.guard) (h2 : a.edges = b.edges) (h3 : a.hi = b.hi) : a = b := by
  cases a; cases b; simp only [BgsRound6Sig.mk.injEq]; exact ⟨h1, h2, h3⟩

private theorem bgsRound5Sig_eq {a b : BgsRound5Sig}
    (h1 : a.guard = b.guard) (h2 : a.edges = b.edges) (h3 : a.hi = b.hi) : a = b := by
  cases a; cases b; simp only [BgsRound5Sig.mk.injEq]; exact ⟨h1, h2, h3⟩

private theorem htLayerSig_eq {l : Fin 4} {a b : HtLayerSig l}
    (h1 : a.wots = b.wots) (h2 : a.auth = b.auth) (h3 : a.hi = b.hi) (h4 : a.ctr = b.ctr) : a = b := by
  cases a; cases b; simp only [HtLayerSig.mk.injEq]; exact ⟨h1, h2, h3, h4⟩

private theorem sig_eq {a b : Sig}
    (h1 : a.rand = b.rand) (h2 : a.uPath = b.uPath) (h3 : a.bgs6 = b.bgs6)
    (h4 : a.bgs7 = b.bgs7) (h5 : a.ht = b.ht) (h6 : a.ctrFts = b.ctrFts) : a = b := by
  cases a; cases b; simp only [Sig.mk.injEq]; exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem nodeOfPrefix_packWords_at (s : Sig) {off : Nat} (k : Fin 182) (hoff : off = 16 * k.val) :
    nodeOfPrefix (Requests.packWords 364 (sigWord s)) off = sigNode s k := by
  subst hoff
  exact nodeOfPrefix_packWords s k

private theorem decodeSigLong_encodeSigLong_ht0 (s : Sig) :
    ({ wots := fun c => nodeOfPrefix (Requests.packWords 364 (sigWord s)) (htSigOff ⟨0, by decide⟩ + 16 * c.val)
       auth := fun k => nodeOfPrefix (Requests.packWords 364 (sigWord s)) (htSigOff ⟨0, by decide⟩ + 16 * htL ⟨0, by decide⟩ + 16 * k.val)
       hi   := (sigPayload s).w02.extractLsb' 0 11
       ctr  := (sigRaw s).ht0 } : HtLayerSig ⟨0, by decide⟩) = s.ht ⟨0, by decide⟩ := by
  refine htLayerSig_eq ?_ ?_ (extract_w02_0 s) rfl
  · funext c
    have hc : c.val < 21 := c.isLt
    refine (nodeOfPrefix_packWords_at s ⟨60 + c.val, by omega⟩ (by dsimp only [htSigOff]; omega)).trans ?_
    unfold sigNode
    simp only [show ¬ (60 + c.val = 0) by omega, show ¬ (60 + c.val < 5) by omega,
      show ¬ (60 + c.val < 54) by omega, show ¬ (60 + c.val < 60) by omega,
      show 60 + c.val < 90 by omega, Nat.add_sub_cancel_left, hc, ↓reduceIte, ↓reduceDIte]
  · funext k
    have hk : k.val < 9 := k.isLt
    refine (nodeOfPrefix_packWords_at s ⟨81 + k.val, by omega⟩ (by dsimp only [htSigOff, htL, htLLo, htLHi]; omega)).trans ?_
    unfold sigNode
    simp only [show ¬ (81 + k.val = 0) by omega, show ¬ (81 + k.val < 5) by omega,
      show ¬ (81 + k.val < 54) by omega, show ¬ (81 + k.val < 60) by omega,
      show 81 + k.val < 90 by omega, show ¬ (81 + k.val - 60 < 21) by omega, ↓reduceIte, ↓reduceDIte]
    exact congrArg (s.ht 0).auth (Fin.ext (by dsimp; omega))

private theorem decodeSigLong_encodeSigLong_ht1 (s : Sig) :
    ({ wots := fun c => nodeOfPrefix (Requests.packWords 364 (sigWord s)) (htSigOff ⟨1, by decide⟩ + 16 * c.val)
       auth := fun k => nodeOfPrefix (Requests.packWords 364 (sigWord s)) (htSigOff ⟨1, by decide⟩ + 16 * htL ⟨1, by decide⟩ + 16 * k.val)
       hi   := (sigPayload s).w13.extractLsb' 0 11
       ctr  := (sigRaw s).ht1 } : HtLayerSig ⟨1, by decide⟩) = s.ht ⟨1, by decide⟩ := by
  refine htLayerSig_eq ?_ ?_ (extract_w13_1 s) rfl
  · funext c
    have hc : c.val < 22 := c.isLt
    refine (nodeOfPrefix_packWords_at s ⟨90 + c.val, by omega⟩ (by dsimp only [htSigOff]; omega)).trans ?_
    unfold sigNode
    simp only [show ¬ (90 + c.val = 0) by omega, show ¬ (90 + c.val < 5) by omega,
      show ¬ (90 + c.val < 54) by omega, show ¬ (90 + c.val < 60) by omega,
      show ¬ (90 + c.val < 90) by omega, show 90 + c.val < 122 by omega,
      Nat.add_sub_cancel_left, hc, ↓reduceIte, ↓reduceDIte]
  · funext k
    have hk : k.val < 10 := k.isLt
    refine (nodeOfPrefix_packWords_at s ⟨112 + k.val, by omega⟩ (by dsimp only [htSigOff, htL, htLLo, htLHi]; omega)).trans ?_
    unfold sigNode
    simp only [show ¬ (112 + k.val = 0) by omega, show ¬ (112 + k.val < 5) by omega,
      show ¬ (112 + k.val < 54) by omega, show ¬ (112 + k.val < 60) by omega,
      show ¬ (112 + k.val < 90) by omega, show 112 + k.val < 122 by omega,
      show ¬ (112 + k.val - 90 < 22) by omega, ↓reduceIte, ↓reduceDIte]
    exact congrArg (s.ht 1).auth (Fin.ext (by dsimp; omega))

private theorem decodeSigLong_encodeSigLong_ht2 (s : Sig) :
    ({ wots := fun c => nodeOfPrefix (Requests.packWords 364 (sigWord s)) (htSigOff ⟨2, by decide⟩ + 16 * c.val)
       auth := fun k => nodeOfPrefix (Requests.packWords 364 (sigWord s)) (htSigOff ⟨2, by decide⟩ + 16 * htL ⟨2, by decide⟩ + 16 * k.val)
       hi   := (sigPayload s).w02.extractLsb' 11 10
       ctr  := (sigRaw s).ht2 } : HtLayerSig ⟨2, by decide⟩) = s.ht ⟨2, by decide⟩ := by
  refine htLayerSig_eq ?_ ?_ (extract_w02_2 s) rfl
  · funext c
    have hc : c.val < 20 := c.isLt
    refine (nodeOfPrefix_packWords_at s ⟨122 + c.val, by omega⟩ (by dsimp only [htSigOff]; omega)).trans ?_
    unfold sigNode
    simp only [show ¬ (122 + c.val = 0) by omega, show ¬ (122 + c.val < 5) by omega,
      show ¬ (122 + c.val < 54) by omega, show ¬ (122 + c.val < 60) by omega,
      show ¬ (122 + c.val < 90) by omega, show ¬ (122 + c.val < 122) by omega,
      show 122 + c.val < 151 by omega, Nat.add_sub_cancel_left, hc, ↓reduceIte, ↓reduceDIte]
  · funext k
    have hk : k.val < 9 := k.isLt
    refine (nodeOfPrefix_packWords_at s ⟨142 + k.val, by omega⟩ (by dsimp only [htSigOff, htL, htLLo, htLHi]; omega)).trans ?_
    unfold sigNode
    simp only [show ¬ (142 + k.val = 0) by omega, show ¬ (142 + k.val < 5) by omega,
      show ¬ (142 + k.val < 54) by omega, show ¬ (142 + k.val < 60) by omega,
      show ¬ (142 + k.val < 90) by omega, show ¬ (142 + k.val < 122) by omega,
      show 142 + k.val < 151 by omega, show ¬ (142 + k.val - 122 < 20) by omega, ↓reduceIte, ↓reduceDIte]
    exact congrArg (s.ht 2).auth (Fin.ext (by dsimp; omega))

private theorem decodeSigLong_encodeSigLong_ht3 (s : Sig) :
    ({ wots := fun c => nodeOfPrefix (Requests.packWords 364 (sigWord s)) (htSigOff ⟨3, by decide⟩ + 16 * c.val)
       auth := fun k => nodeOfPrefix (Requests.packWords 364 (sigWord s)) (htSigOff ⟨3, by decide⟩ + 16 * htL ⟨3, by decide⟩ + 16 * k.val)
       hi   := (sigPayload s).w13.extractLsb' 11 11
       ctr  := (sigRaw s).ht3 } : HtLayerSig ⟨3, by decide⟩) = s.ht ⟨3, by decide⟩ := by
  refine htLayerSig_eq ?_ ?_ (extract_w13_3 s) rfl
  · funext c
    have hc : c.val < 22 := c.isLt
    refine (nodeOfPrefix_packWords_at s ⟨151 + c.val, by omega⟩ (by dsimp only [htSigOff]; omega)).trans ?_
    unfold sigNode
    simp only [show ¬ (151 + c.val = 0) by omega, show ¬ (151 + c.val < 5) by omega,
      show ¬ (151 + c.val < 54) by omega, show ¬ (151 + c.val < 60) by omega,
      show ¬ (151 + c.val < 90) by omega, show ¬ (151 + c.val < 122) by omega,
      show ¬ (151 + c.val < 151) by omega, Nat.add_sub_cancel_left, hc, ↓reduceIte, ↓reduceDIte]
  · funext k
    have hk : k.val < 9 := k.isLt
    refine (nodeOfPrefix_packWords_at s ⟨173 + k.val, by omega⟩ (by dsimp only [htSigOff, htL, htLLo, htLHi]; omega)).trans ?_
    unfold sigNode
    simp only [show ¬ (173 + k.val = 0) by omega, show ¬ (173 + k.val < 5) by omega,
      show ¬ (173 + k.val < 54) by omega, show ¬ (173 + k.val < 60) by omega,
      show ¬ (173 + k.val < 90) by omega, show ¬ (173 + k.val < 122) by omega,
      show ¬ (173 + k.val < 151) by omega, show ¬ (173 + k.val - 151 < 22) by omega, ↓reduceIte, ↓reduceDIte]
    exact congrArg (s.ht 3).auth (Fin.ext (by dsimp; omega))

private theorem decodeSigLong_encodeSigLong_bgs6 (s : Sig) (ri : Fin 7) :
    ({ guard := nodeOfPrefix (Requests.packWords 364 (sigWord s)) (80 + 112 * ri.val)
       edges := fun j => nodeOfPrefix (Requests.packWords 364 (sigWord s)) (80 + 112 * ri.val + 16 + 16 * j.val)
       hi    := (sigFtsTop s).extractLsb' (5 * ri.val) 5 } : BgsRound6Sig) = s.bgs6 ri := by
  have hri : ri.val < 7 := ri.isLt
  refine bgsRound6Sig_eq ?_ ?_ (extract_sigFtsTop_bgs6 s ri)
  · refine (nodeOfPrefix_packWords_at s ⟨5 + 7 * ri.val, by omega⟩ (by dsimp only; omega)).trans ?_
    unfold sigNode
    simp only [show ¬ (5 + 7 * ri.val = 0) by omega, show ¬ (5 + 7 * ri.val < 5) by omega,
      show 5 + 7 * ri.val < 54 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left,
      show (7 * ri.val) % 7 = 0 by omega]
    exact congrArg (fun r => (s.bgs6 r).guard) (Fin.ext (by dsimp; omega))
  · funext j
    have hj : j.val < 6 := j.isLt
    refine (nodeOfPrefix_packWords_at s ⟨6 + 7 * ri.val + j.val, by omega⟩ (by dsimp only; omega)).trans ?_
    unfold sigNode
    simp only [show ¬ (6 + 7 * ri.val + j.val = 0) by omega,
      show ¬ (6 + 7 * ri.val + j.val < 5) by omega,
      show 6 + 7 * ri.val + j.val < 54 by omega, ↓reduceIte, ↓reduceDIte,
      show 6 + 7 * ri.val + j.val - 5 = 7 * ri.val + (j.val + 1) by omega,
      show (7 * ri.val + (j.val + 1)) % 7 = j.val + 1 by omega,
      show ¬ (j.val + 1 = 0) by omega]
    have hri' : (⟨(7 * ri.val + (j.val + 1)) / 7, by omega⟩ : Fin 7) = ri := Fin.ext (by dsimp; omega)
    have hj' : (⟨j.val + 1 - 1, by omega⟩ : Fin 6) = j := Fin.ext rfl
    rw [hri', hj']

private theorem decodeSigLong_encodeSigLong_bgs7 (s : Sig) :
    ({ guard := nodeOfPrefix (Requests.packWords 364 (sigWord s)) 864
       edges := fun j => nodeOfPrefix (Requests.packWords 364 (sigWord s)) (864 + 16 + 16 * j.val)
       hi    := (sigFtsTop s).extractLsb' 35 4 } : BgsRound5Sig) = s.bgs7 := by
  refine bgsRound5Sig_eq ?_ ?_ (extract_sigFtsTop_bgs7 s)
  · exact (nodeOfPrefix_packWords_at s ⟨54, by decide⟩ rfl).trans rfl
  · funext j
    have hj : j.val < 5 := j.isLt
    refine (nodeOfPrefix_packWords_at s ⟨55 + j.val, by omega⟩ (by dsimp only; omega)).trans ?_
    unfold sigNode
    simp only [show ¬ (55 + j.val = 0) by omega, show ¬ (55 + j.val < 5) by omega,
      show ¬ (55 + j.val < 54) by omega, show 55 + j.val < 60 by omega, ↓reduceIte, ↓reduceDIte,
      show 55 + j.val - 54 = j.val + 1 by omega, show ¬ (j.val + 1 = 0) by omega]
    exact congrArg s.bgs7.edges (Fin.ext rfl)

theorem decodeSigLong_encodeSigLong (s : Sig) : decodeSigLong (encodeSigLong s) = s := by
  unfold decodeSigLong encodeSigLong
  rw [CounterWire.read_writeLong]
  dsimp only
  refine sig_eq ?_ ?_ ?_ ?_ ?_ rfl
  · exact nodeOfPrefix_packWords_at s ⟨0, by decide⟩ rfl
  · funext k
    have hk : k.val < 4 := k.isLt
    refine (nodeOfPrefix_packWords_at s ⟨1 + k.val, by omega⟩ (by dsimp only; omega)).trans ?_
    unfold sigNode
    simp only [show ¬ (1 + k.val = 0) by omega, show 1 + k.val < 5 by omega, ↓reduceIte, ↓reduceDIte]
    exact congrArg s.uPath (Fin.ext (by dsimp; omega))
  · funext ri; exact decodeSigLong_encodeSigLong_bgs6 s ri
  · exact decodeSigLong_encodeSigLong_bgs7 s
  · funext l
    match l with
    | ⟨0, _⟩ => exact decodeSigLong_encodeSigLong_ht0 s
    | ⟨1, _⟩ => exact decodeSigLong_encodeSigLong_ht1 s
    | ⟨2, _⟩ => exact decodeSigLong_encodeSigLong_ht2 s
    | ⟨3, _⟩ => exact decodeSigLong_encodeSigLong_ht3 s

theorem encodeSigLong_injective : Function.Injective encodeSigLong :=
  Function.LeftInverse.injective decodeSigLong_encodeSigLong

private theorem sigNode_decodeSigLong (b : Bytes 2938) (m : Fin 182) :
    sigNode (decodeSigLong b) m = nodeOfPrefix (CounterWire.readLong b).1.nodes (16 * m.val) := by
  cases hrl : CounterWire.readLong b with
  | mk p c =>
    unfold sigNode decodeSigLong
    rw [hrl]
    dsimp only
    by_cases c0 : m.val = 0
    · simp only [c0, ↓reduceIte]
    · by_cases c1 : m.val < 5
      · simp only [c0, c1, ↓reduceIte, ↓reduceDIte]
        exact congrArg (nodeOfPrefix p.nodes) (by omega)
      · by_cases c2 : m.val < 54
        · simp only [c0, c1, c2, ↓reduceIte, ↓reduceDIte]
          by_cases cs : (m.val - 5) % 7 = 0
          · simp only [cs, ↓reduceIte]; exact congrArg (nodeOfPrefix p.nodes) (by omega)
          · simp only [cs, ↓reduceIte]; exact congrArg (nodeOfPrefix p.nodes) (by omega)
        · by_cases c2b : m.val < 60
          · simp only [c0, c1, c2, c2b, ↓reduceIte, ↓reduceDIte]
            by_cases cs : m.val - 54 = 0
            · simp only [cs, ↓reduceIte]; exact congrArg (nodeOfPrefix p.nodes) (by omega)
            · simp only [cs, ↓reduceIte]; exact congrArg (nodeOfPrefix p.nodes) (by omega)
          · by_cases c3 : m.val < 90
            · simp only [c0, c1, c2, c2b, c3, ↓reduceIte, ↓reduceDIte]
              by_cases cw : m.val - 60 < 21
              · simp only [cw, ↓reduceDIte]; exact congrArg (nodeOfPrefix p.nodes) (by dsimp only [htSigOff]; omega)
              · simp only [cw, ↓reduceDIte]; exact congrArg (nodeOfPrefix p.nodes) (by dsimp only [htSigOff, htL, htLLo, htLHi]; omega)
            · by_cases c4 : m.val < 122
              · simp only [c0, c1, c2, c2b, c3, c4, ↓reduceIte, ↓reduceDIte]
                by_cases cw : m.val - 90 < 22
                · simp only [cw, ↓reduceDIte]; exact congrArg (nodeOfPrefix p.nodes) (by dsimp only [htSigOff]; omega)
                · simp only [cw, ↓reduceDIte]; exact congrArg (nodeOfPrefix p.nodes) (by dsimp only [htSigOff, htL, htLLo, htLHi]; omega)
              · by_cases c5 : m.val < 151
                · simp only [c0, c1, c2, c2b, c3, c4, c5, ↓reduceIte, ↓reduceDIte]
                  by_cases cw : m.val - 122 < 20
                  · simp only [cw, ↓reduceDIte]; exact congrArg (nodeOfPrefix p.nodes) (by dsimp only [htSigOff]; omega)
                  · simp only [cw, ↓reduceDIte]; exact congrArg (nodeOfPrefix p.nodes) (by dsimp only [htSigOff, htL, htLLo, htLHi]; omega)
                · simp only [c0, c1, c2, c2b, c3, c4, c5, ↓reduceIte, ↓reduceDIte]
                  by_cases cw : m.val - 151 < 22
                  · simp only [cw, ↓reduceDIte]; exact congrArg (nodeOfPrefix p.nodes) (by dsimp only [htSigOff]; omega)
                  · simp only [cw, ↓reduceDIte]; exact congrArg (nodeOfPrefix p.nodes) (by dsimp only [htSigOff, htL, htLLo, htLHi]; omega)

set_option backward.isDefEq.respectTransparency false in
private theorem sigPayload_decodeSigLong (b : Bytes 2938) :
    sigPayload (decodeSigLong b) = (CounterWire.readLong b).1 := by
  cases hrl : CounterWire.readLong b with
  | mk p c =>
    cases p with
    | mk nodes w02 w13 bgs =>
      have hnodes : Requests.packWords 364 (sigWord (decodeSigLong b)) = nodes := by
        have hw : ∀ k : Fin 364,
            (Requests.packWords 364 (sigWord (decodeSigLong b))).extractLsb' (64 * k.val) 64 =
            nodes.extractLsb' (64 * k.val) 64 := by
          intro k
          have hu := Requests.unpackWord_packWords (sigWord (decodeSigLong b)) k
          unfold Requests.unpackWord at hu
          rw [hu]
          unfold sigWord
          rw [sigNode_decodeSigLong b ⟨k.val / 2, by omega⟩, hrl]
          dsimp only [nodeOfPrefix]
          by_cases hodd : k.val % 2 = 1
          · simp only [hodd, ↓reduceIte]; congr 1; omega
          · simp only [hodd, ↓reduceIte]; congr 1; omega
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hk : i / 64 < 364 := by omega
        have hmod : i % 64 < 64 := Nat.mod_lt _ (by decide)
        have h1 := congrArg (fun v => v.getLsbD (i % 64)) (hw ⟨i / 64, hk⟩)
        simp only [BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and] at h1
        rwa [show 64 * (i / 64) + i % 64 = i by omega] at h1
      have hw02 : BitVec.cast (by decide : 10 + 11 = 21)
          (BitVec.cast (by decide : htMaxOdd 2 = 10) (sigWotsTop (decodeSigLong b) 2) ++
           BitVec.cast (by decide : htMaxOdd 0 = 11) (sigWotsTop (decodeSigLong b) 0)) = w02 := by
        have h0 : BitVec.cast (by decide : htMaxOdd 0 = 11) (sigWotsTop (decodeSigLong b) 0) =
            w02.extractLsb' 0 11 := by
          unfold sigWotsTop decodeSigLong; rw [hrl]; rfl
        have h2 : BitVec.cast (by decide : htMaxOdd 2 = 10) (sigWotsTop (decodeSigLong b) 2) =
            w02.extractLsb' 11 10 := by
          unfold sigWotsTop decodeSigLong; rw [hrl]; rfl
        rw [h0, h2]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_cast, BitVec.getLsbD_append]
        by_cases h11 : i < 11
        · rw [if_pos h11, BitVec.getLsbD_extractLsb', decide_eq_true h11, Bool.true_and, Nat.zero_add]
        · rw [if_neg h11, BitVec.getLsbD_extractLsb', decide_eq_true (show i - 11 < 10 by omega),
              Bool.true_and, show 11 + (i - 11) = i by omega]
      have hw13 : BitVec.cast (by decide : 11 + 11 = 22)
          (BitVec.cast (by decide : htMaxOdd 3 = 11) (sigWotsTop (decodeSigLong b) 3) ++
           BitVec.cast (by decide : htMaxOdd 1 = 11) (sigWotsTop (decodeSigLong b) 1)) = w13 := by
        have h1 : BitVec.cast (by decide : htMaxOdd 1 = 11) (sigWotsTop (decodeSigLong b) 1) =
            w13.extractLsb' 0 11 := by
          unfold sigWotsTop decodeSigLong; rw [hrl]; rfl
        have h3 : BitVec.cast (by decide : htMaxOdd 3 = 11) (sigWotsTop (decodeSigLong b) 3) =
            w13.extractLsb' 11 11 := by
          unfold sigWotsTop decodeSigLong; rw [hrl]; rfl
        rw [h1, h3]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_cast, BitVec.getLsbD_append]
        by_cases h11 : i < 11
        · rw [if_pos h11, BitVec.getLsbD_extractLsb', decide_eq_true h11, Bool.true_and, Nat.zero_add]
        · rw [if_neg h11, BitVec.getLsbD_extractLsb', decide_eq_true (show i - 11 < 11 by omega),
              Bool.true_and, show 11 + (i - 11) = i by omega]
      have hbgs : sigFtsTop (decodeSigLong b) = bgs := by
        unfold sigFtsTop decodeSigLong
        rw [hrl]; dsimp only
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_cast]
        by_cases h35 : i < 35
        · rw [bv_append_lt _ _ (by omega)]
          by_cases h30 : i < 30
          · rw [bv_append_lt _ _ (by omega)]
            by_cases h25 : i < 25
            · rw [bv_append_lt _ _ (by omega)]
              by_cases h20 : i < 20
              · rw [bv_append_lt _ _ (by omega)]
                by_cases h15 : i < 15
                · rw [bv_append_lt _ _ (by omega)]
                  by_cases h10 : i < 10
                  · rw [bv_append_lt _ _ (by omega)]
                    by_cases h5 : i < 5
                    · rw [bv_append_lt _ _ h5, BitVec.getLsbD_extractLsb', decide_eq_true h5, Bool.true_and]
                      exact congrArg bgs.getLsbD (by change 5 * 0 + i = i; omega)
                    · rw [bv_append_ge _ _ h5, BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]
                      exact congrArg bgs.getLsbD (by change 5 * 1 + (i - 5) = i; omega)
                  · rw [bv_append_ge _ _ (by omega), BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]
                    exact congrArg bgs.getLsbD (by change 5 * 2 + (i - (5 + 5)) = i; omega)
                · rw [bv_append_ge _ _ (by omega), BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]
                  exact congrArg bgs.getLsbD (by change 5 * 3 + (i - (5 + (5 + 5))) = i; omega)
              · rw [bv_append_ge _ _ (by omega), BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]
                exact congrArg bgs.getLsbD (by change 5 * 4 + (i - (5 + (5 + (5 + 5)))) = i; omega)
            · rw [bv_append_ge _ _ (by omega), BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]
              exact congrArg bgs.getLsbD (by change 5 * 5 + (i - (5 + (5 + (5 + (5 + 5))))) = i; omega)
          · rw [bv_append_ge _ _ (by omega), BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]
            exact congrArg bgs.getLsbD (by change 5 * 6 + (i - (5 + (5 + (5 + (5 + (5 + 5)))))) = i; omega)
        · rw [bv_append_ge _ _ (by omega), BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]
          exact congrArg bgs.getLsbD (by omega)
      unfold sigPayload
      rw [hnodes, hw02, hw13, hbgs]

private theorem sigRaw_decodeSigLong (b : Bytes 2938) :
    sigRaw (decodeSigLong b) = (CounterWire.readLong b).2 := by
  unfold sigRaw decodeSigLong
  cases h : CounterWire.readLong b with
  | mk p c => cases c; rfl

theorem encodeSigLong_decodeSigLong (b : Bytes 2938) : encodeSigLong (decodeSigLong b) = b := by
  unfold encodeSigLong
  rw [sigPayload_decodeSigLong, sigRaw_decodeSigLong, CounterWire.write_readLong]

end WireBijection

/-! ### Pure Functional Alternating 128/129-bit BGS-CC Specification (`6c × 7 + 5e × 1`, `u = 4, two_seeds`) -/

def bgsGuardChainF (h : Hash) (ri ow lf : Nat) (treeIdx : BitVec 64)
    (node : Node129) (start : Nat) : Nat → Node129
  | 0 => node
  | steps + 1 =>
    let nxt := stepNode (start + 1) (h (reqBgsGuard ri ow lf start treeIdx node))
    bgsGuardChainF h ri ow lf treeIdx nxt (start + 1) steps

theorem bgsGuardChainF_add (h : Hash) (ri ow lf : Nat) (treeIdx : BitVec 64)
    (node : Node129) (start a b : Nat) :
    bgsGuardChainF h ri ow lf treeIdx (bgsGuardChainF h ri ow lf treeIdx node start a) (start + a) b =
    bgsGuardChainF h ri ow lf treeIdx node start (a + b) := by
  induction a generalizing node start with
  | zero => simp [bgsGuardChainF]
  | succ a ih =>
    simp only [bgsGuardChainF, Nat.succ_add]
    have heq : start + (a + 1) = (start + 1) + a := by omega
    rw [heq]; exact ih _ (start + 1)

theorem bgsGuardChainF_top_even (h : Hash) (ri ow lf : Nat) (treeIdx : BitVec 64)
    (node : Node129) (h0 : node.2.2 = 0#1) :
    ∀ steps : Nat, steps % 2 = 0 → (bgsGuardChainF h ri ow lf treeIdx node 0 steps).2.2 = 0#1 := by
  suffices ∀ (start steps : Nat) (n : Node129), (steps = 0 → n.2.2 = 0#1) →
      (start + steps) % 2 = 0 → (bgsGuardChainF h ri ow lf treeIdx n start steps).2.2 = 0#1 by
    intro steps hev; exact this 0 steps node (fun _ => h0) (by omega)
  intro start steps
  induction steps generalizing start with
  | zero => intro n hn _; exact hn rfl
  | succ steps ih =>
    intro n _ hev
    simp only [bgsGuardChainF]
    exact ih (start + 1) _ (fun hs0 => by subst hs0; exact stepNode_top_even (by omega) _) (by omega)

def bgsEdgeChainF (h : Hash) (ri ow d idx : Nat) (treeIdx : BitVec 64)
    (node : Node129) (start : Nat) : Nat → Node129
  | 0 => node
  | steps + 1 =>
    let nxt := stepNode (start + 1) (h (reqBgsEdge ri ow d idx start treeIdx node))
    bgsEdgeChainF h ri ow d idx treeIdx nxt (start + 1) steps

theorem bgsEdgeChainF_add (h : Hash) (ri ow d idx : Nat) (treeIdx : BitVec 64)
    (node : Node129) (start a b : Nat) :
    bgsEdgeChainF h ri ow d idx treeIdx (bgsEdgeChainF h ri ow d idx treeIdx node start a) (start + a) b =
    bgsEdgeChainF h ri ow d idx treeIdx node start (a + b) := by
  induction a generalizing node start with
  | zero => simp [bgsEdgeChainF]
  | succ a ih =>
    simp only [bgsEdgeChainF, Nat.succ_add]
    have heq : start + (a + 1) = (start + 1) + a := by omega
    rw [heq]; exact ih _ (start + 1)

theorem bgsEdgeChainF_top_even (h : Hash) (ri ow d idx : Nat) (treeIdx : BitVec 64)
    (node : Node129) (h0 : node.2.2 = 0#1) :
    ∀ steps : Nat, steps % 2 = 0 → (bgsEdgeChainF h ri ow d idx treeIdx node 0 steps).2.2 = 0#1 := by
  suffices ∀ (start steps : Nat) (n : Node129), (steps = 0 → n.2.2 = 0#1) →
      (start + steps) % 2 = 0 → (bgsEdgeChainF h ri ow d idx treeIdx n start steps).2.2 = 0#1 by
    intro steps hev; exact this 0 steps node (fun _ => h0) (by omega)
  intro start steps
  induction steps generalizing start with
  | zero => intro n hn _; exact hn rfl
  | succ steps ih =>
    intro n _ hev
    simp only [bgsEdgeChainF]
    exact ih (start + 1) _ (fun hs0 => by subst hs0; exact stepNode_top_even (by omega) _) (by omega)

/-- 128-bit BGS secret leaf (`two_seeds`: 1 `PRF_BGS` per pair of leaves `(2p, 2p+1)`!). -/
def bgsSkLeafF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) (ri ow lf : Nat) : Node129 :=
  let ans := h (reqPrfBgs ri ow (lf / 2) treeIdx skSeed)
  node128To129 (if lf % 2 = 0 then loNode ans else hiNode ans)

theorem bgsSkLeafF_top (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) (ri ow lf : Nat) :
    (bgsSkLeafF h skSeed treeIdx ri ow lf).2.2 = 0#1 := rfl

/-- Round depth `L(ri)`: `6` for `ri < 7`, `5` for `ri = 7`. -/
def bgsDepth (ri : Nat) : Nat := if ri = 7 then 5 else 6

/-- Round edge/guard chain length `c(ri, d)`. -/
def bgsCAt (ri d : Nat) : Nat :=
  if ri = 7 then
    if h : d < 6 then bgsC5 ⟨d, h⟩ else 0
  else
    if h : d < 7 then bgsC6 ⟨d, h⟩ else 0

/-- 128-bit node (as `Node129` with `top = 0#1`) in owner tree `(ri, ow)` at depth `d`. -/
def bgsOwnerNodeF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ri ow : Nat) (nextRoots : Nat → Node129) : (d : Nat) → (idx : Nat) → Node129
  | d, p =>
    let L := bgsDepth ri
    if _heq : d = L then
      let sk := bgsSkLeafF h skSeed treeIdx ri ow p
      let gEnd := bgsGuardChainF h ri ow p treeIdx sk 0 (bgsCAt ri L)
      node128To129 (loNode (h (reqBgsLeaf ri ow p treeIdx gEnd (nextRoots p))))
    else if hd : d < L then
      let cd := bgsCAt ri d
      let leftRaw := bgsOwnerNodeF h skSeed treeIdx ri ow nextRoots (d + 1) (2 * p)
      let rightRaw := bgsOwnerNodeF h skSeed treeIdx ri ow nextRoots (d + 1) (2 * p + 1)
      let leftEnd := bgsEdgeChainF h ri ow d (2 * p) treeIdx leftRaw 0 cd
      let rightEnd := bgsEdgeChainF h ri ow d (2 * p + 1) treeIdx rightRaw 0 cd
      let ans := h (reqBgsMerge ri ow d p treeIdx leftEnd rightEnd)
      if ri ≠ 0 ∧ d = 0 ∧ p = 0 then loNode129 ans else node128To129 (loNode ans)
    else (0#64, 0#64, 0#1)
termination_by d => bgsDepth ri - d

theorem bgsOwnerNodeF_top (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ri ow : Nat) (nextRoots : Nat → Node129) (d idx : Nat) (hd : d ≠ 0) :
    (bgsOwnerNodeF h skSeed treeIdx ri ow nextRoots d idx).2.2 = 0#1 := by
  rw [bgsOwnerNodeF]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h3.2.1 hd
  · rfl
  · rfl

/-- 128-bit owner roots of round `ri` (`ri = 7` down to `0`). -/
def bgsRoundRootF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) : (ri : Nat) → (ow : Nat) → Node129
  | ri, ow =>
    let nextRoots : Nat → Node129 :=
      if _hlt : ri < 7 then fun lf => bgsRoundRootF h skSeed treeIdx (ri + 1) lf
      else fun _ => (0#64, 0#64, 0#1)
    bgsOwnerNodeF h skSeed treeIdx ri ow nextRoots 0 0
termination_by ri => 7 - ri

def bgsNextRootsF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) (ri : Nat) : Nat → Node129 :=
  if ri < 7 then fun lf => bgsRoundRootF h skSeed treeIdx (ri + 1) lf
  else fun _ => (0#64, 0#64, 0#1)

theorem bgsRoundRootF_eq (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) (ri ow : Nat) :
    bgsRoundRootF h skSeed treeIdx ri ow =
      bgsOwnerNodeF h skSeed treeIdx ri ow (bgsNextRootsF h skSeed treeIdx ri) 0 0 := by
  unfold bgsNextRootsF
  rw [bgsRoundRootF]
  simp only [dite_eq_ite]

/-- BGS top 4-level binary Merkle tree over the 16 round-0 owner roots (`lvl = 4` leaves = low 128b, `lvl = 0` root). -/
def bgsTopNodeF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) : (lvl : Nat) → (idx : Nat) → Node
  | 4, ow => node129To128 (bgsRoundRootF h skSeed treeIdx 0 ow)
  | lvl, p =>
    if lvl < 4 then
      let l := bgsTopNodeF h skSeed treeIdx (lvl + 1) (2 * p)
      let r := bgsTopNodeF h skSeed treeIdx (lvl + 1) (2 * p + 1)
      loNode (h (reqBgsTopMerge lvl p treeIdx l r))
    else (0#64, 0#64)
termination_by lvl => 4 - lvl

def bgsRootF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) : Node :=
  bgsTopNodeF h skSeed treeIdx 0 0

/-- Slot-width predicate for BGS round `ri < 7` (`slot 0 = guard`, `slot k+1 = edge at d = 5 - k`). -/
def bgs6SlotWide (cw : Fin 6804) : Fin 7 → Bool
  | ⟨0, _⟩ => stepWide (11 - unrankCw6 cw ⟨6, by decide⟩)
  | ⟨k + 1, hk⟩ => stepWide (bgsC6 ⟨5 - k, by omega⟩ - unrankCw6 cw ⟨5 - k, by omega⟩)

/-- Slot-width predicate for BGS round `7` (`slot 0 = guard`, `slot k+1 = edge at d = 4 - k`). -/
def bgs5SlotWide (cw : Fin 3404) : Fin 6 → Bool
  | ⟨0, _⟩ => stepWide (13 - unrankCw5 cw ⟨5, by decide⟩)
  | ⟨k + 1, hk⟩ => stepWide (bgsC5 ⟨4 - k, by omega⟩ - unrankCw5 cw ⟨4 - k, by omega⟩)

theorem wideTotal_bgs6SlotWide (cw : Fin 6804) : wideTotal (bgs6SlotWide cw) ≤ 5 := by
  have hw := unrankCw6_wideCount cw
  unfold wideTotal
  rw [Fin.sum_univ_seven] at hw ⊢
  change (if stepWide (11 - unrankCw6 cw 6) then 1 else 0) +
    (if stepWide (bgsC6 5 - unrankCw6 cw 5) then 1 else 0) +
    (if stepWide (bgsC6 4 - unrankCw6 cw 4) then 1 else 0) +
    (if stepWide (bgsC6 3 - unrankCw6 cw 3) then 1 else 0) +
    (if stepWide (bgsC6 2 - unrankCw6 cw 2) then 1 else 0) +
    (if stepWide (bgsC6 1 - unrankCw6 cw 1) then 1 else 0) +
    (if stepWide (bgsC6 0 - unrankCw6 cw 0) then 1 else 0) ≤ 5
  change (if stepWide (bgsC6 0 - unrankCw6 cw 0) then 1 else 0) +
    (if stepWide (bgsC6 1 - unrankCw6 cw 1) then 1 else 0) +
    (if stepWide (bgsC6 2 - unrankCw6 cw 2) then 1 else 0) +
    (if stepWide (bgsC6 3 - unrankCw6 cw 3) then 1 else 0) +
    (if stepWide (bgsC6 4 - unrankCw6 cw 4) then 1 else 0) +
    (if stepWide (bgsC6 5 - unrankCw6 cw 5) then 1 else 0) +
    (if stepWide (11 - unrankCw6 cw 6) then 1 else 0) ≤ 5 at hw
  omega

theorem wideTotal_bgs5SlotWide (cw : Fin 3404) : wideTotal (bgs5SlotWide cw) ≤ 4 := by
  have hw := unrankCw5_wideCount cw
  unfold wideTotal
  rw [Fin.sum_univ_six] at hw ⊢
  change (if stepWide (13 - unrankCw5 cw 5) then 1 else 0) +
    (if stepWide (bgsC5 4 - unrankCw5 cw 4) then 1 else 0) +
    (if stepWide (bgsC5 3 - unrankCw5 cw 3) then 1 else 0) +
    (if stepWide (bgsC5 2 - unrankCw5 cw 2) then 1 else 0) +
    (if stepWide (bgsC5 1 - unrankCw5 cw 1) then 1 else 0) +
    (if stepWide (bgsC5 0 - unrankCw5 cw 0) then 1 else 0) ≤ 4
  change (if stepWide (bgsC5 0 - unrankCw5 cw 0) then 1 else 0) +
    (if stepWide (bgsC5 1 - unrankCw5 cw 1) then 1 else 0) +
    (if stepWide (bgsC5 2 - unrankCw5 cw 2) then 1 else 0) +
    (if stepWide (bgsC5 3 - unrankCw5 cw 3) then 1 else 0) +
    (if stepWide (bgsC5 4 - unrankCw5 cw 4) then 1 else 0) +
    (if stepWide (13 - unrankCw5 cw 5) then 1 else 0) ≤ 4 at hw
  omega

def bgsSignRound6F (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ri : Fin 7) (ow lf : Nat) (cw : Fin 6804) : BgsRound6Sig :=
  let e := unrankCw6 cw
  let nr := bgsNextRootsF h skSeed treeIdx ri.val
  let sk := bgsSkLeafF h skSeed treeIdx ri.val ow lf
  let g129 := bgsGuardChainF h ri.val ow lf treeIdx sk 0 (11 - e ⟨6, by decide⟩)
  let e129 : Fin 6 → Node129 := fun j =>
    let d := 5 - j.val
    let cd := bgsC6 ⟨d, by omega⟩
    let sibIdx := (lf / 2 ^ j.val) ^^^ 1
    let sibRaw := bgsOwnerNodeF h skSeed treeIdx ri.val ow nr (d + 1) sibIdx
    bgsEdgeChainF h ri.val ow d sibIdx treeIdx sibRaw 0 (cd - e ⟨d, by omega⟩)
  let slotBits : Fin 7 → BitVec 1
    | ⟨0, _⟩ => g129.2.2
    | ⟨k + 1, hk⟩ => (e129 ⟨k, by omega⟩).2.2
  { guard := node129To128 g129
    edges := fun j => node129To128 (e129 j)
    hi    := packWideBits 5 (bgs6SlotWide cw) slotBits }

def bgsSignRound5F (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ow lf : Nat) (cw : Fin 3404) : BgsRound5Sig :=
  let e := unrankCw5 cw
  let nr := bgsNextRootsF h skSeed treeIdx 7
  let sk := bgsSkLeafF h skSeed treeIdx 7 ow lf
  let g129 := bgsGuardChainF h 7 ow lf treeIdx sk 0 (13 - e ⟨5, by decide⟩)
  let e129 : Fin 5 → Node129 := fun j =>
    let d := 4 - j.val
    let cd := bgsC5 ⟨d, by omega⟩
    let sibIdx := (lf / 2 ^ j.val) ^^^ 1
    let sibRaw := bgsOwnerNodeF h skSeed treeIdx 7 ow nr (d + 1) sibIdx
    bgsEdgeChainF h 7 ow d sibIdx treeIdx sibRaw 0 (cd - e ⟨d, by omega⟩)
  let slotBits : Fin 6 → BitVec 1
    | ⟨0, _⟩ => g129.2.2
    | ⟨k + 1, hk⟩ => (e129 ⟨k, by omega⟩).2.2
  { guard := node129To128 g129
    edges := fun j => node129To128 (e129 j)
    hi    := packWideBits 4 (bgs5SlotWide cw) slotBits }

def bgsSignUPathF (h : Hash) (skSeed : Node) (treeIdx : BitVec 64) (uIdx : Nat) : Fin 4 → Node :=
  fun k =>
    let lvl := 3 - k.val
    bgsTopNodeF h skSeed treeIdx (lvl + 1) ((uIdx / 2 ^ k.val) ^^^ 1)

/-- Reconstruct 129-bit guard node for round `ri < 7`. -/
def bgs6Guard129 (cw : Fin 6804) (rsig : BgsRound6Sig) : Node129 :=
  (rsig.guard.1, rsig.guard.2, unpackWideBit (bgs6SlotWide cw) rsig.hi ⟨0, by decide⟩)

/-- Reconstruct 129-bit edge sibling `k` (`d = 5 - k`) for round `ri < 7`. -/
def bgs6Edge129 (cw : Fin 6804) (rsig : BgsRound6Sig) (k : Fin 6) : Node129 :=
  ((rsig.edges k).1, (rsig.edges k).2, unpackWideBit (bgs6SlotWide cw) rsig.hi ⟨k.val + 1, by omega⟩)

/-- Reconstruct 129-bit guard node for round `7`. -/
def bgs5Guard129 (cw : Fin 3404) (rsig : BgsRound5Sig) : Node129 :=
  (rsig.guard.1, rsig.guard.2, unpackWideBit (bgs5SlotWide cw) rsig.hi ⟨0, by decide⟩)

/-- Reconstruct 129-bit edge sibling `k` (`d = 4 - k`) for round `7`. -/
def bgs5Edge129 (cw : Fin 3404) (rsig : BgsRound5Sig) (k : Fin 5) : Node129 :=
  ((rsig.edges k).1, (rsig.edges k).2, unpackWideBit (bgs5SlotWide cw) rsig.hi ⟨k.val + 1, by omega⟩)

/-- Canonicality check on BGS packed `hi` fields: unused high bits must be `0`. -/
def bgsCanonical (dec : HMsgDecoded) (bgs6 : Fin 7 → BgsRound6Sig) (bgs7 : BgsRound5Sig) : Bool :=
  decide ((∀ ri : Fin 7, (bgs6 ri).hi.toNat < 2 ^ wideTotal (bgs6SlotWide (dec.cws6 ri))) ∧
    bgs7.hi.toNat < 2 ^ wideTotal (bgs5SlotWide dec.cw7))

/-- BGS verify climb for a round `ri < 7` (`L = 6`). -/
def bgsVerifyClimbEdge6F (h : Hash) (treeIdx : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 6804) (rsig : BgsRound6Sig) (leafNode : Node129) : (k : Nat) → Node129
  | 0 => leafNode
  | k + 1 =>
    let cur := bgsVerifyClimbEdge6F h treeIdx ri ow lf cw rsig leafNode k
    if hk : k < 6 then
      let e := unrankCw6 cw
      let d := 5 - k
      let cd := bgsC6 ⟨d, by omega⟩
      let myIdx := lf / 2 ^ k
      let sibIdx := myIdx ^^^ 1
      let pathEnd := bgsEdgeChainF h ri.val ow d myIdx treeIdx cur 0 cd
      let sibNode := bgs6Edge129 cw rsig ⟨k, hk⟩
      let ed := e ⟨d, by omega⟩
      let sibEnd := bgsEdgeChainF h ri.val ow d sibIdx treeIdx sibNode (cd - ed) ed
      let left := if myIdx % 2 = 0 then pathEnd else sibEnd
      let right := if myIdx % 2 = 0 then sibEnd else pathEnd
      let ans := h (reqBgsMerge ri.val ow d (myIdx / 2) treeIdx left right)
      if ri.val ≠ 0 ∧ d = 0 ∧ myIdx / 2 = 0 then loNode129 ans else node128To129 (loNode ans)
    else cur

def bgsVerifyRound6F (h : Hash) (treeIdx : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 6804) (rsig : BgsRound6Sig) (childRoot : Node129) : Node129 :=
  let e := unrankCw6 cw
  let e6 := e ⟨6, by decide⟩
  let g11 := bgsGuardChainF h ri.val ow lf treeIdx (bgs6Guard129 cw rsig) (11 - e6) e6
  let leafNode := node128To129 (loNode (h (reqBgsLeaf ri.val ow lf treeIdx g11 childRoot)))
  bgsVerifyClimbEdge6F h treeIdx ri ow lf cw rsig leafNode 6

/-- BGS verify climb for round `7` (`L = 5`). -/
def bgsVerifyClimbEdge5F (h : Hash) (treeIdx : BitVec 64) (ow lf : Nat)
    (cw : Fin 3404) (rsig : BgsRound5Sig) (leafNode : Node129) : (k : Nat) → Node129
  | 0 => leafNode
  | k + 1 =>
    let cur := bgsVerifyClimbEdge5F h treeIdx ow lf cw rsig leafNode k
    if hk : k < 5 then
      let e := unrankCw5 cw
      let d := 4 - k
      let cd := bgsC5 ⟨d, by omega⟩
      let myIdx := lf / 2 ^ k
      let sibIdx := myIdx ^^^ 1
      let pathEnd := bgsEdgeChainF h 7 ow d myIdx treeIdx cur 0 cd
      let sibNode := bgs5Edge129 cw rsig ⟨k, hk⟩
      let ed := e ⟨d, by omega⟩
      let sibEnd := bgsEdgeChainF h 7 ow d sibIdx treeIdx sibNode (cd - ed) ed
      let left := if myIdx % 2 = 0 then pathEnd else sibEnd
      let right := if myIdx % 2 = 0 then sibEnd else pathEnd
      let ans := h (reqBgsMerge 7 ow d (myIdx / 2) treeIdx left right)
      if (7 : Nat) ≠ 0 ∧ d = 0 ∧ myIdx / 2 = 0 then loNode129 ans else node128To129 (loNode ans)
    else cur

def bgsVerifyRound5F (h : Hash) (treeIdx : BitVec 64) (ow lf : Nat)
    (cw : Fin 3404) (rsig : BgsRound5Sig) (childRoot : Node129) : Node129 :=
  let e := unrankCw5 cw
  let e5 := e ⟨5, by decide⟩
  let g13 := bgsGuardChainF h 7 ow lf treeIdx (bgs5Guard129 cw rsig) (13 - e5) e5
  let leafNode := node128To129 (loNode (h (reqBgsLeaf 7 ow lf treeIdx g13 childRoot)))
  bgsVerifyClimbEdge5F h treeIdx ow lf cw rsig leafNode 5

def bgsVerifyRoundsF (h : Hash) (dec : HMsgDecoded)
    (bgs6 : Fin 7 → BgsRound6Sig) (bgs7 : BgsRound5Sig) : (k : Nat) → Node129
  | 0 => (0#64, 0#64, 0#1)
  | k + 1 =>
    let child := bgsVerifyRoundsF h dec bgs6 bgs7 k
    if hk0 : k = 0 then
      bgsVerifyRound5F h (BitVec.ofNat 64 dec.treeIdx.val) (dec.leaves6 ⟨6, by decide⟩).val
        dec.leaf7.val dec.cw7 bgs7 child
    else if hk : k < 8 then
      let ri : Fin 7 := ⟨7 - k, by omega⟩
      let ow := if h0 : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val
      bgsVerifyRound6F h (BitVec.ofNat 64 dec.treeIdx.val) ri ow
        (dec.leaves6 ri).val (dec.cws6 ri) (bgs6 ri) child
    else child

def bgsVerifyTopClimbF (h : Hash) (treeIdx : BitVec 64) (uIdx : Nat)
    (uPath : Fin 4 → Node) (r0Root : Node) : (k : Nat) → Node
  | 0 => r0Root
  | k + 1 =>
    let cur := bgsVerifyTopClimbF h treeIdx uIdx uPath r0Root k
    if hk : k < 4 then
      let lvl := 3 - k
      let idx := uIdx / 2 ^ k
      let sib := uPath ⟨k, hk⟩
      let left := if idx % 2 = 0 then cur else sib
      let right := if idx % 2 = 0 then sib else cur
      loNode (h (reqBgsTopMerge lvl (idx / 2) treeIdx left right))
    else cur

def bgsVerifyF (h : Hash) (dec : HMsgDecoded) (uPath : Fin 4 → Node)
    (bgs6 : Fin 7 → BgsRound6Sig) (bgs7 : BgsRound5Sig) : Node :=
  let r0Root := node129To128 (bgsVerifyRoundsF h dec bgs6 bgs7 8)
  bgsVerifyTopClimbF h (BitVec.ofNat 64 dec.treeIdx.val) dec.uIdx.val uPath r0Root 4

/-! ### Pure Functional 4-Layer WOTS+C + Partial-Tree XMSS Hypertree (`N = [512, 1024, 512, 419]`) -/

def wotsChainF (h : Hash) (layer : Fin 4) (lf ch : Nat) (htTree : BitVec 64)
    (node : Node129) (start : Nat) : Nat → Node129
  | 0 => node
  | steps + 1 =>
    let nxt := stepNode (start + 1) (h (reqWotsStep layer.val lf ch start htTree node))
    wotsChainF h layer lf ch htTree nxt (start + 1) steps

theorem wotsChainF_add (h : Hash) (layer : Fin 4) (lf ch : Nat) (htTree : BitVec 64)
    (node : Node129) (start a b : Nat) :
    wotsChainF h layer lf ch htTree (wotsChainF h layer lf ch htTree node start a) (start + a) b =
    wotsChainF h layer lf ch htTree node start (a + b) := by
  induction a generalizing node start with
  | zero => simp [wotsChainF]
  | succ a ih =>
    simp only [wotsChainF, Nat.succ_add]
    have heq : start + (a + 1) = (start + 1) + a := by omega
    rw [heq]; exact ih _ (start + 1)

theorem wotsChainF_top_even (h : Hash) (layer : Fin 4) (lf ch : Nat) (htTree : BitVec 64)
    (node : Node129) (h0 : node.2.2 = 0#1) :
    ∀ steps : Nat, steps % 2 = 0 → (wotsChainF h layer lf ch htTree node 0 steps).2.2 = 0#1 := by
  suffices ∀ (start steps : Nat) (n : Node129), (steps = 0 → n.2.2 = 0#1) →
      (start + steps) % 2 = 0 → (wotsChainF h layer lf ch htTree n start steps).2.2 = 0#1 by
    intro steps hev; exact this 0 steps node (fun _ => h0) (by omega)
  intro start steps
  induction steps generalizing start with
  | zero => intro n hn _; exact hn rfl
  | succ steps ih =>
    intro n _ hev
    simp only [wotsChainF]
    exact ih (start + 1) _ (fun hs0 => by subst hs0; exact stepNode_top_even (by omega) _) (by omega)

/-- 128-bit WOTS secret seed (`two_seeds`: 1 `PRF_WOTS` per pair of chains `(2p, 2p+1)`!). -/
def wotsSkF (h : Hash) (skSeed : Node) (layer : Fin 4) (htTree : BitVec 64) (lf ch : Nat) : Node129 :=
  let ans := h (reqPrfWots layer.val lf (ch / 2) htTree skSeed)
  node128To129 (if ch % 2 = 0 then loNode ans else hiNode ans)

theorem wotsSkF_top (h : Hash) (skSeed : Node) (layer : Fin 4) (htTree : BitVec 64) (lf ch : Nat) :
    (wotsSkF h skSeed layer htTree lf ch).2.2 = 0#1 := rfl

def wotsLeafRootF (h : Hash) (skSeed : Node) (layer : Fin 4) (htTree : BitVec 64) (lf : Nat) : Node :=
  let ends : Fin (htL layer) → Node129 := fun c =>
    wotsChainF h layer lf c.val htTree (wotsSkF h skSeed layer htTree lf c.val) 0 (htW layer - 1)
  loNode (h (reqWotsCompress (htL layer) (htL_le_22 layer) layer.val lf htTree ends))

/-- Slot-width predicate for WOTS layer `l` given masked digest words `(lo, hi)`. -/
def wotsSlotWide (l : Fin 4) (lo hi : BitVec 64) : Fin (htL l) → Bool :=
  fun c => wotsStepWide (extractDigit l lo hi c)

theorem wideTotal_wotsSlotWide (l : Fin 4) (lo hi : BitVec 64) :
    wideTotal (wotsSlotWide l lo hi) = oddCount l lo hi := by
  unfold wideTotal wotsSlotWide oddCount wotsStepWide
  refine Finset.sum_congr rfl fun c _ => ?_
  simp

theorem wideTotal_wotsSlotWide_le (l : Fin 4) (lo hi : BitVec 64)
    (hacc : wotsAccept l lo hi = true) :
    wideTotal (wotsSlotWide l lo hi) ≤ htMaxOdd l := by
  rw [wideTotal_wotsSlotWide]
  unfold wotsAccept at hacc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  exact hacc.2

/-- Reconstruct 129-bit WOTS signature node for chain `c`. -/
def wotsSig129 (l : Fin 4) (lo hi : BitVec 64) (lsig : HtLayerSig l) (c : Fin (htL l)) : Node129 :=
  ((lsig.wots c).1, (lsig.wots c).2, unpackWideBit (wotsSlotWide l lo hi) lsig.hi c)

/-- Active node count at height `ht` of an `N`-leaf left-balanced bottom-up Merkle tree.
    For `N = 419`: `419, 210, 105, 53, 27, 14, 7, 4, 2, 1`. -/
def xmssLevelCount : Nat → Nat → Nat
  | cnt, 0 => cnt
  | cnt, ht + 1 => xmssLevelCount ((cnt + 1) / 2) ht

theorem xmssLevelCount_succ_right (cnt ht : Nat) :
    xmssLevelCount cnt (ht + 1) = (xmssLevelCount cnt ht + 1) / 2 := by
  induction ht generalizing cnt with
  | zero => rfl
  | succ ht ih => exact ih ((cnt + 1) / 2)

theorem xmssLevelCount_top (layer : Fin 4) : xmssLevelCount (htN layer) (htH layer) = 1 := by
  fin_cases layer <;> decide

/-- Number of XMSS merges along the verification climb for `(layer, lf)`. -/
def xmssMergeCount (layer : Fin 4) (lf : Nat) : Nat :=
  ∑ k : Fin (htH layer), if ((lf / 2 ^ k.val) ^^^ 1) < xmssLevelCount (htN layer) k.val then 1 else 0

theorem xmssMergeCount_le (layer : Fin 4) (lf : Nat) : xmssMergeCount layer lf ≤ htH layer := by
  unfold xmssMergeCount
  calc (∑ k : Fin (htH layer), if ((lf / 2 ^ k.val) ^^^ 1) < xmssLevelCount (htN layer) k.val then 1 else 0)
      ≤ ∑ _k : Fin (htH layer), 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
    _ = htH layer := by simp

/-- Left-balanced Merkle tree node at `(ht, idx)` (promotes odd trailing node unchanged!). -/
def xmssNodeF (h : Hash) (skSeed : Node) (layer : Fin 4) (htTree : BitVec 64) :
    (ht : Nat) → (idx : Nat) → Node
  | 0, lf => wotsLeafRootF h skSeed layer htTree lf
  | ht + 1, p =>
    let prevCnt := xmssLevelCount (htN layer) ht
    if 2 * p + 1 < prevCnt then
      let l := xmssNodeF h skSeed layer htTree ht (2 * p)
      let r := xmssNodeF h skSeed layer htTree ht (2 * p + 1)
      loNode (h (reqXmssNode layer.val (ht + 1) p htTree l r))
    else
      xmssNodeF h skSeed layer htTree ht (2 * p)

def xmssRootF (h : Hash) (skSeed : Node) (layer : Fin 4) (htTree : BitVec 64) : Node :=
  xmssNodeF h skSeed layer htTree (htH layer) 0

def xmssAuthF (h : Hash) (skSeed : Node) (layer : Fin 4) (htTree : BitVec 64) (lf : Nat) :
    Fin (htH layer) → Node :=
  fun k =>
    let sib := (lf / 2 ^ k.val) ^^^ 1
    if sib < xmssLevelCount (htN layer) k.val then
      xmssNodeF h skSeed layer htTree k.val sib
    else (0#64, 0#64)

/-- Partial-tree XMSS verification climb with canonical zero check on promoted odd levels. -/
def xmssClimbOptF (h : Hash) (layer : Fin 4) (htTree : BitVec 64) (lf : Nat)
    (leafVal : Node) (auth : Fin (htH layer) → Node) : (k : Nat) → Option Node
  | 0 => some leafVal
  | k + 1 => do
    let cur ← xmssClimbOptF h layer htTree lf leafVal auth k
    if hk : k < htH layer then
      let idx := lf / 2 ^ k
      let sibIdx := idx ^^^ 1
      let sib := auth ⟨k, hk⟩
      if sibIdx < xmssLevelCount (htN layer) k then
        let left := if idx % 2 = 0 then cur else sib
        let right := if idx % 2 = 0 then sib else cur
        some (loNode (h (reqXmssNode layer.val (k + 1) (idx / 2) htTree left right)))
      else
        if sib = (0#64, 0#64) then some cur else none
    else some cur

/-- Split `treeIdx ∈ [0, 419 * 2^28)` into `(leaf_i, htTree_i)` for layer `i ∈ Fin 4`. -/
def layerShift : Fin 4 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 9
  | ⟨2, _⟩ => 19
  | ⟨3, _⟩ => 28

def htLeafIdx (treeIdx : Nat) (l : Fin 4) : Nat :=
  (treeIdx / 2 ^ layerShift l) % 2 ^ htH l

def htTreeAddr (treeIdx : Nat) (l : Fin 4) : BitVec 64 :=
  BitVec.ofNat 64 (treeIdx / 2 ^ (layerShift l + htH l))

theorem htLeafIdx_lt_htN (treeIdx : Fin HT_TOTAL_TREES) (l : Fin 4) :
    htLeafIdx treeIdx.val l < htN l := by
  have hlt : treeIdx.val < 419 * 2 ^ 28 := treeIdx.isLt
  fin_cases l
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · unfold htLeafIdx layerShift htH htN
    have hdiv : treeIdx.val / 2 ^ 28 < 419 := by omega
    rw [Nat.mod_eq_of_lt (by omega : treeIdx.val / 2 ^ 28 < 2 ^ 9)]
    exact hdiv

/-! ### Bounded Grinding Loops & Top-Level `v3KeygenF`, `v3SignStructF`, `v3VerifyStructF` -/

def findCtrAux (pred : Nat → Bool) : (fuel ctr : Nat) → Option Nat
  | 0, _ => none
  | fuel + 1, ctr => if pred ctr then some ctr else findCtrAux pred fuel (ctr + 1)

def findFtsCtrF (h : Hash) (r : Node) (msg : Message) : Option Nat :=
  findCtrAux (fun ctr => hmsgAccept (h (reqHMsg ctr r msg))) (BGS_GM + 1) 0

def findWotsCtrF (h : Hash) (layer : Fin 4) (lf : Nat) (htTree : BitVec 64) (cur : Node) : Option Nat :=
  findCtrAux (fun ctr => wotsAnswer layer (h (reqWotsDigest layer.val lf ctr htTree cur))) (htGm layer + 1) 0

def skSeedOf (sk : SecretKey) : Node := (sk.extractLsb' 0 64, sk.extractLsb' 64 64)
def skPrfOf (sk : SecretKey) : Node := (sk.extractLsb' 128 64, sk.extractLsb' 192 64)

def packNode16 (n : Node) : PublicKey :=
  n.2 ++ n.1

def unpackNode16 (pk : PublicKey) : Node :=
  (pk.extractLsb' 0 64, pk.extractLsb' 64 64)

theorem unpackNode16_packNode16 (n : Node) : unpackNode16 (packNode16 n) = n := by
  refine Prod.ext ?_ ?_
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [unpackNode16, packNode16, BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [BitVec.getLsbD_append, if_pos hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [unpackNode16, packNode16, BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)), Nat.add_sub_cancel_left]

def v3KeygenF (h : Hash) (sk : SecretKey) : PublicKey :=
  packNode16 (xmssRootF h (skSeedOf sk) ⟨3, by decide⟩ 0#64)

def v3SignHtLayerF (h : Hash) (skSeed : Node) (treeIdx : Nat) (l : Fin 4) (cur : Node) :
    Option (HtLayerSig l × Node) := do
  let lf := htLeafIdx treeIdx l
  let ta := htTreeAddr treeIdx l
  let ctr ← findWotsCtrF h l lf ta cur
  let ans := h (reqWotsDigest l.val lf ctr ta cur)
  let lo := wotsLoMask (ans.extractLsb' 0 64)
  let hi := ans.extractLsb' 64 64
  let w129 : Fin (htL l) → Node129 := fun c =>
    wotsChainF h l lf c.val ta (wotsSkF h skSeed l ta lf c.val) 0 (extractDigit l lo hi c)
  let auth := xmssAuthF h skSeed l ta lf
  let root := xmssRootF h skSeed l ta
  return ({
    wots := fun c => node129To128 (w129 c)
    auth := auth
    hi   := packWideBits (htMaxOdd l) (wotsSlotWide l lo hi) (fun c => (w129 c).2.2)
    ctr  := BitVec.ofNat (htCtrBits l) ctr }, root)

def v3SignStructF (h : Hash) (sk : SecretKey) (msg : Message) : Option Sig := do
  let skSeed := skSeedOf sk
  let skPrf := skPrfOf sk
  let r := saltNode (h (reqPrfMsg skPrf msg))
  let ctrFts ← findFtsCtrF h r msg
  let dec := decodeHMsg (h (reqHMsg ctrFts r msg))
  let tIdx := BitVec.ofNat 64 dec.treeIdx.val
  let uPath := bgsSignUPathF h skSeed tIdx dec.uIdx.val
  let bgs6 : Fin 7 → BgsRound6Sig := fun ri =>
    let ow := if h0 : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val
    bgsSignRound6F h skSeed tIdx ri ow (dec.leaves6 ri).val (dec.cws6 ri)
  let bgs7 := bgsSignRound5F h skSeed tIdx (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.cw7
  let rBgs := bgsRootF h skSeed tIdx
  let (ls0, r0) ← v3SignHtLayerF h skSeed dec.treeIdx.val ⟨0, by decide⟩ rBgs
  let (ls1, r1) ← v3SignHtLayerF h skSeed dec.treeIdx.val ⟨1, by decide⟩ r0
  let (ls2, r2) ← v3SignHtLayerF h skSeed dec.treeIdx.val ⟨2, by decide⟩ r1
  let (ls3, _r3) ← v3SignHtLayerF h skSeed dec.treeIdx.val ⟨3, by decide⟩ r2
  return {
    rand := r
    uPath := uPath
    bgs6 := bgs6
    bgs7 := bgs7
    ht := fun l => match l with
      | ⟨0, _⟩ => ls0
      | ⟨1, _⟩ => ls1
      | ⟨2, _⟩ => ls2
      | ⟨3, _⟩ => ls3
    ctrFts := BitVec.ofNat 26 ctrFts }

def v3VerifyHtLayerF (h : Hash) (treeIdx : Nat) (l : Fin 4) (lsig : HtLayerSig l) (cur : Node) :
    Option Node := do
  let lf := htLeafIdx treeIdx l
  let ta := htTreeAddr treeIdx l
  let ans := h (reqWotsDigest l.val lf lsig.ctr.toNat ta cur)
  if !wotsAnswer l ans then none
  else
    let lo := wotsLoMask (ans.extractLsb' 0 64)
    let hi := ans.extractLsb' 64 64
    if !(decide (lsig.hi.toNat < 2 ^ wideTotal (wotsSlotWide l lo hi))) then none
    else
      let ends : Fin (htL l) → Node129 := fun c =>
        let d := extractDigit l lo hi c
        wotsChainF h l lf c.val ta (wotsSig129 l lo hi lsig c) d (htW l - 1 - d)
      let leafRoot := loNode (h (reqWotsCompress (htL l) (htL_le_22 l) l.val lf ta ends))
      xmssClimbOptF h l ta lf leafRoot lsig.auth (htH l)

def v3VerifyStructF (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) : Bool :=
  let ans := h (reqHMsg sig.ctrFts.toNat sig.rand msg)
  if !hmsgAccept ans then false
  else
    let dec := decodeHMsg ans
    let rBgs := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
    if !bgsCanonical dec sig.bgs6 sig.bgs7 then false
    else
      match v3VerifyHtLayerF h dec.treeIdx.val ⟨0, by decide⟩ (sig.ht ⟨0, by decide⟩) rBgs with
      | none => false
      | some r0 =>
        match v3VerifyHtLayerF h dec.treeIdx.val ⟨1, by decide⟩ (sig.ht ⟨1, by decide⟩) r0 with
        | none => false
        | some r1 =>
          match v3VerifyHtLayerF h dec.treeIdx.val ⟨2, by decide⟩ (sig.ht ⟨2, by decide⟩) r1 with
          | none => false
          | some r2 =>
            match v3VerifyHtLayerF h dec.treeIdx.val ⟨3, by decide⟩ (sig.ht ⟨3, by decide⟩) r2 with
            | none => false
            | some r3 => decide (r3 = unpackNode16 pk)

/-! ### Compression Bound Function & Bounded Query Predicate -/

/-- Exact deterministic compression count for signing (all non-grinding queries):
    `1 (PRF_MSG) + 720,927 (BGS) + 589,823 (L0) + 1,009,663 (L1) + 684,543 (L2) + 394,697 (L3) = 3,399,654`. -/
def SIGN_DET_COMPS : Nat := 3371238

/-- Exact keygen compression count (`L3: N = 419, w = 43, l = 22, two_seeds`). -/
def KEYGEN_COMPS : Nat := 394697

/-- Exact keygen raw hash call count (`L3: 419 * (11 + 22*42 + 1) + 418 = 392,602`). -/
def KEYGEN_CALLS : Nat := 392602

def findCtrSteps (pred : Nat → Bool) : (fuel ctr : Nat) → Nat
  | 0, _ => 0
  | fuel + 1, ctr => if pred ctr then 1 else 1 + findCtrSteps pred fuel (ctr + 1)

def signCompBoundF (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let skSeed := skSeedOf sk
  let skPrf := skPrfOf sk
  let r := saltNode (h (reqPrfMsg skPrf msg))
  let sFts := findCtrSteps (fun ctr => hmsgAccept (h (reqHMsg ctr r msg))) (BGS_GM + 1) 0
  match findFtsCtrF h r msg with
  | none => 1 + sFts
  | some ctrFts =>
    let dec := decodeHMsg (h (reqHMsg ctrFts r msg))
    let tIdx := dec.treeIdx.val
    let rBgs := bgsRootF h skSeed (BitVec.ofNat 64 tIdx)
    let r0 := xmssRootF h skSeed ⟨0, by decide⟩ (htTreeAddr tIdx ⟨0, by decide⟩)
    let r1 := xmssRootF h skSeed ⟨1, by decide⟩ (htTreeAddr tIdx ⟨1, by decide⟩)
    let r2 := xmssRootF h skSeed ⟨2, by decide⟩ (htTreeAddr tIdx ⟨2, by decide⟩)
    let s0 := findCtrSteps (fun ctr =>
      wotsAnswer ⟨0, by decide⟩ (h (reqWotsDigest 0 (htLeafIdx tIdx ⟨0, by decide⟩) ctr (htTreeAddr tIdx ⟨0, by decide⟩) rBgs)))
      (htGm ⟨0, by decide⟩ + 1) 0
    let s1 := findCtrSteps (fun ctr =>
      wotsAnswer ⟨1, by decide⟩ (h (reqWotsDigest 1 (htLeafIdx tIdx ⟨1, by decide⟩) ctr (htTreeAddr tIdx ⟨1, by decide⟩) r0)))
      (htGm ⟨1, by decide⟩ + 1) 0
    let s2 := findCtrSteps (fun ctr =>
      wotsAnswer ⟨2, by decide⟩ (h (reqWotsDigest 2 (htLeafIdx tIdx ⟨2, by decide⟩) ctr (htTreeAddr tIdx ⟨2, by decide⟩) r1)))
      (htGm ⟨2, by decide⟩ + 1) 0
    let s3 := findCtrSteps (fun ctr =>
      wotsAnswer ⟨3, by decide⟩ (h (reqWotsDigest 3 (htLeafIdx tIdx ⟨3, by decide⟩) ctr (htTreeAddr tIdx ⟨3, by decide⟩) r2)))
      (htGm ⟨3, by decide⟩ + 1) 0
    SIGN_DET_COMPS + sFts + s0 + s1 + s2 + s3

/-- Oracle query helper in `OracleComp HashSpec`. -/
def queryH (q : Query) : OracleComp HashSpec (BitVec 256) :=
  liftM (HashSpec.query q)

/-- Exact number of raw `HashSpec` calls made along the `evalWithAnswerFn h` execution path. -/
def hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => 1 + next (h q)) p

theorem hashCalls_pure {α : Type} (h : Hash) (a : α) :
    hashCalls h (pure a : OracleComp HashSpec α) = 0 := rfl

theorem hashCalls_queryH (h : Hash) (q : Query) :
    hashCalls h (queryH q) = 1 := rfl

theorem hashCalls_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    hashCalls h (p >>= k) = hashCalls h p + hashCalls h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [hashCalls]
  | query_bind q f ih =>
    rw [bind_assoc, evalWithAnswerFn_bind]
    change 1 + hashCalls h (f (h q) >>= k) =
      (1 + hashCalls h (f (h q))) + hashCalls h (k (evalWithAnswerFn h (f (h q))))
    rw [ih, Nat.add_assoc]

/-- Every oracle query issued by `program` has block count `< 6` (i.e. `≤ 6` blocks = 384 B). -/
def AllQueriesBounded {α : Type} (p : OracleComp HashSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ next => q.1 < 6 ∧ ∀ y, next y) p

theorem allQueriesBounded_pure {α : Type} (a : α) :
    AllQueriesBounded (pure a : OracleComp HashSpec α) := trivial

theorem allQueriesBounded_bind {α β : Type} {p : OracleComp HashSpec α}
    {k : α → OracleComp HashSpec β}
    (hp : AllQueriesBounded p) (hk : ∀ a, AllQueriesBounded (k a)) :
    AllQueriesBounded (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hk a
  | query_bind q f ih =>
    rw [bind_assoc]
    exact ⟨hp.1, fun y => ih y (hp.2 y)⟩

/-- Exact raw hash call count of `v3VerifyStructF` on accepted runs (safe lower bound otherwise). -/
def verifyCallsF (h : Hash) (msg : Message) (sig : Sig) : Nat :=
  let ans := h (reqHMsg sig.ctrFts.toNat sig.rand msg)
  if !hmsgAccept ans then 1
  else
    let dec := decodeHMsg ans
    let rBgs := bgsVerifyF h dec sig.uPath sig.bgs6 sig.bgs7
    if !bgsCanonical dec sig.bgs6 sig.bgs7 then 483
    else
      483 +
      match v3VerifyHtLayerF h dec.treeIdx.val ⟨0, by decide⟩ (sig.ht ⟨0, by decide⟩) rBgs with
      | none => 1
      | some r0 => 464 +
        match v3VerifyHtLayerF h dec.treeIdx.val ⟨1, by decide⟩ (sig.ht ⟨1, by decide⟩) r0 with
        | none => 1
        | some r1 => 429 +
          match v3VerifyHtLayerF h dec.treeIdx.val ⟨2, by decide⟩ (sig.ht ⟨2, by decide⟩) r1 with
          | none => 1
          | some r2 => 545 +
            match v3VerifyHtLayerF h dec.treeIdx.val ⟨3, by decide⟩ (sig.ht ⟨3, by decide⟩) r2 with
            | none => 1
            | some _ => 419 + xmssMergeCount ⟨3, by decide⟩ (htLeafIdx dec.treeIdx.val ⟨3, by decide⟩)

/-- Exact raw hash call count of `v3SignStructF` (stops on first failed grind loop). -/
def signCallsF (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let skSeed := skSeedOf sk
  let skPrf := skPrfOf sk
  let r := saltNode (h (reqPrfMsg skPrf msg))
  let sFts := findCtrSteps (fun ctr => hmsgAccept (h (reqHMsg ctr r msg))) (BGS_GM + 1) 0
  1 +
  match findFtsCtrF h r msg with
  | none => sFts
  | some ctrFts =>
    let dec := decodeHMsg (h (reqHMsg ctrFts r msg))
    let tIdx := dec.treeIdx.val
    let rBgs := bgsRootF h skSeed (BitVec.ofNat 64 tIdx)
    let s0 := findCtrSteps (fun ctr =>
      wotsAnswer ⟨0, by decide⟩ (h (reqWotsDigest 0 (htLeafIdx tIdx ⟨0, by decide⟩) ctr (htTreeAddr tIdx ⟨0, by decide⟩) rBgs)))
      (htGm ⟨0, by decide⟩ + 1) 0
    sFts + 737567 + s0 +
    match findWotsCtrF h ⟨0, by decide⟩ (htLeafIdx tIdx ⟨0, by decide⟩) (htTreeAddr tIdx ⟨0, by decide⟩) rBgs with
    | none => 0
    | some _ =>
      let r0 := xmssRootF h skSeed ⟨0, by decide⟩ (htTreeAddr tIdx ⟨0, by decide⟩)
      let s1 := findCtrSteps (fun ctr =>
        wotsAnswer ⟨1, by decide⟩ (h (reqWotsDigest 1 (htLeafIdx tIdx ⟨1, by decide⟩) ctr (htTreeAddr tIdx ⟨1, by decide⟩) r0)))
        (htGm ⟨1, by decide⟩ + 1) 0
      587263 + s1 +
      match findWotsCtrF h ⟨1, by decide⟩ (htLeafIdx tIdx ⟨1, by decide⟩) (htTreeAddr tIdx ⟨1, by decide⟩) r0 with
      | none => 0
      | some _ =>
        let r1 := xmssRootF h skSeed ⟨1, by decide⟩ (htTreeAddr tIdx ⟨1, by decide⟩)
        let s2 := findCtrSteps (fun ctr =>
          wotsAnswer ⟨2, by decide⟩ (h (reqWotsDigest 2 (htLeafIdx tIdx ⟨2, by decide⟩) ctr (htTreeAddr tIdx ⟨2, by decide⟩) r1)))
          (htGm ⟨2, by decide⟩ + 1) 0
        959487 + s2 +
        match findWotsCtrF h ⟨2, by decide⟩ (htLeafIdx tIdx ⟨2, by decide⟩) (htTreeAddr tIdx ⟨2, by decide⟩) r1 with
        | none => 0
        | some _ =>
          let r2 := xmssRootF h skSeed ⟨2, by decide⟩ (htTreeAddr tIdx ⟨2, by decide⟩)
          let s3 := findCtrSteps (fun ctr =>
            wotsAnswer ⟨3, by decide⟩ (h (reqWotsDigest 3 (htLeafIdx tIdx ⟨3, by decide⟩) ctr (htTreeAddr tIdx ⟨3, by decide⟩) r2)))
            (htGm ⟨3, by decide⟩ + 1) 0
          681983 + s3 +
          match findWotsCtrF h ⟨3, by decide⟩ (htLeafIdx tIdx ⟨3, by decide⟩) (htTreeAddr tIdx ⟨3, by decide⟩) r2 with
          | none => 0
          | some _ => 392602

/-! ### Deterministic Correctness (`v3_correct_det`) -/

private theorem findCtrAux_spec (pred : Nat → Bool) :
    ∀ (fuel ctr x : Nat), findCtrAux pred fuel ctr = some x →
      pred x = true ∧ ctr ≤ x ∧ x < ctr + fuel
  | 0, _, _, h => by simp [findCtrAux] at h
  | fuel + 1, ctr, x, h => by
    unfold findCtrAux at h
    split_ifs at h with hp
    · injection h with hx; subst hx; exact ⟨hp, le_refl _, by omega⟩
    · have ih := findCtrAux_spec pred fuel (ctr + 1) x h
      exact ⟨ih.1, by omega, by omega⟩

private theorem nat_xor_one (n : Nat) :
    n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  by_cases hpar : n % 2 = 0
  · rw [if_pos hpar]
    obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
    cases k with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      have h1 : Nat.testBit 1 (k + 1) = false := by simp [Nat.testBit_succ]
      rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      have hd : (2 * q + 1) / 2 = (2 * q) / 2 := by omega
      rw [hd]
  · rw [if_neg hpar]
    obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    cases k with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      have h1 : Nat.testBit 1 (k + 1) = false := by simp [Nat.testBit_succ]
      rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      have hd : (2 * q + 1 - 1) / 2 = (2 * q + 1) / 2 := by omega
      rw [hd]

private theorem pair_left_eq (idx : Nat) :
    (if idx % 2 = 0 then idx else idx ^^^ 1) = 2 * (idx / 2) := by
  rw [nat_xor_one]; split_ifs <;> omega

private theorem pair_right_eq (idx : Nat) :
    (if idx % 2 = 0 then idx ^^^ 1 else idx) = 2 * (idx / 2) + 1 := by
  rw [nat_xor_one]; split_ifs <;> omega

private theorem bgs6Guard129_sign (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ri : Fin 7) (ow lf : Nat) (cw : Fin 6804) :
    bgs6Guard129 cw (bgsSignRound6F h skSeed treeIdx ri ow lf cw) =
    bgsGuardChainF h ri.val ow lf treeIdx (bgsSkLeafF h skSeed treeIdx ri.val ow lf) 0
      (11 - unrankCw6 cw ⟨6, by decide⟩) := by
  unfold bgs6Guard129 bgsSignRound6F
  dsimp only
  set g := bgsGuardChainF h ri.val ow lf treeIdx (bgsSkLeafF h skSeed treeIdx ri.val ow lf) 0
    (11 - unrankCw6 cw ⟨6, by decide⟩)
  refine Prod.ext rfl (Prod.ext rfl ?_)
  by_cases hw : bgs6SlotWide cw ⟨0, by decide⟩ = true
  · rw [unpackWideBit_packWideBits _ _ (wideTotal_bgs6SlotWide cw) ⟨0, by decide⟩ hw]
  · unfold unpackWideBit
    rw [if_neg hw]
    have hev : (11 - unrankCw6 cw ⟨6, by decide⟩) % 2 = 0 := by
      unfold bgs6SlotWide stepWide at hw
      simp only [decide_eq_true_eq] at hw; omega
    exact (bgsGuardChainF_top_even h ri.val ow lf treeIdx _ (bgsSkLeafF_top ..) _ hev).symm

private theorem bgs6Edge129_sign (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ri : Fin 7) (ow lf : Nat) (cw : Fin 6804) (k : Fin 6) :
    bgs6Edge129 cw (bgsSignRound6F h skSeed treeIdx ri ow lf cw) k =
    bgsEdgeChainF h ri.val ow (5 - k.val) ((lf / 2 ^ k.val) ^^^ 1) treeIdx
      (bgsOwnerNodeF h skSeed treeIdx ri.val ow (bgsNextRootsF h skSeed treeIdx ri.val)
        (5 - k.val + 1) ((lf / 2 ^ k.val) ^^^ 1))
      0 (bgsC6 ⟨5 - k.val, by omega⟩ - unrankCw6 cw ⟨5 - k.val, by omega⟩) := by
  unfold bgs6Edge129 bgsSignRound6F
  dsimp only
  refine Prod.ext rfl (Prod.ext rfl ?_)
  by_cases hw : bgs6SlotWide cw ⟨k.val + 1, by omega⟩ = true
  · exact unpackWideBit_packWideBits _ _ (wideTotal_bgs6SlotWide cw) ⟨k.val + 1, by omega⟩ hw
  · unfold unpackWideBit
    rw [if_neg hw]
    have hev : (bgsC6 ⟨5 - k.val, by omega⟩ - unrankCw6 cw ⟨5 - k.val, by omega⟩) % 2 = 0 := by
      unfold bgs6SlotWide stepWide at hw
      simp only [decide_eq_true_eq] at hw; omega
    exact (bgsEdgeChainF_top_even h ri.val ow (5 - k.val) _ treeIdx _ (bgsOwnerNodeF_top _ _ _ _ _ _ _ _ (by omega)) _ hev).symm

private theorem bgs5Guard129_sign (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ow lf : Nat) (cw : Fin 3404) :
    bgs5Guard129 cw (bgsSignRound5F h skSeed treeIdx ow lf cw) =
    bgsGuardChainF h 7 ow lf treeIdx (bgsSkLeafF h skSeed treeIdx 7 ow lf) 0
      (13 - unrankCw5 cw ⟨5, by decide⟩) := by
  unfold bgs5Guard129 bgsSignRound5F
  dsimp only
  refine Prod.ext rfl (Prod.ext rfl ?_)
  by_cases hw : bgs5SlotWide cw ⟨0, by decide⟩ = true
  · rw [unpackWideBit_packWideBits _ _ (wideTotal_bgs5SlotWide cw) ⟨0, by decide⟩ hw]
  · unfold unpackWideBit
    rw [if_neg hw]
    have hev : (13 - unrankCw5 cw ⟨5, by decide⟩) % 2 = 0 := by
      unfold bgs5SlotWide stepWide at hw
      simp only [decide_eq_true_eq] at hw; omega
    exact (bgsGuardChainF_top_even h 7 ow lf treeIdx _ (bgsSkLeafF_top ..) _ hev).symm

private theorem bgs5Edge129_sign (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ow lf : Nat) (cw : Fin 3404) (k : Fin 5) :
    bgs5Edge129 cw (bgsSignRound5F h skSeed treeIdx ow lf cw) k =
    bgsEdgeChainF h 7 ow (4 - k.val) ((lf / 2 ^ k.val) ^^^ 1) treeIdx
      (bgsOwnerNodeF h skSeed treeIdx 7 ow (bgsNextRootsF h skSeed treeIdx 7)
        (4 - k.val + 1) ((lf / 2 ^ k.val) ^^^ 1))
      0 (bgsC5 ⟨4 - k.val, by omega⟩ - unrankCw5 cw ⟨4 - k.val, by omega⟩) := by
  unfold bgs5Edge129 bgsSignRound5F
  dsimp only
  refine Prod.ext rfl (Prod.ext rfl ?_)
  by_cases hw : bgs5SlotWide cw ⟨k.val + 1, by omega⟩ = true
  · exact unpackWideBit_packWideBits _ _ (wideTotal_bgs5SlotWide cw) ⟨k.val + 1, by omega⟩ hw
  · unfold unpackWideBit
    rw [if_neg hw]
    have hev : (bgsC5 ⟨4 - k.val, by omega⟩ - unrankCw5 cw ⟨4 - k.val, by omega⟩) % 2 = 0 := by
      unfold bgs5SlotWide stepWide at hw
      simp only [decide_eq_true_eq] at hw; omega
    exact (bgsEdgeChainF_top_even h 7 ow (4 - k.val) _ treeIdx _ (bgsOwnerNodeF_top _ _ _ _ _ _ _ _ (by omega)) _ hev).symm

private theorem bgsVerifyClimbEdge6F_eq (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ri : Fin 7) (ow lf : Nat) (cw : Fin 6804) :
    ∀ k ≤ 6,
      bgsVerifyClimbEdge6F h treeIdx ri ow lf cw
        (bgsSignRound6F h skSeed treeIdx ri ow lf cw)
        (bgsOwnerNodeF h skSeed treeIdx ri.val ow (bgsNextRootsF h skSeed treeIdx ri.val) 6 lf) k =
      bgsOwnerNodeF h skSeed treeIdx ri.val ow (bgsNextRootsF h skSeed treeIdx ri.val) (6 - k) (lf / 2 ^ k)
  | 0, _ => by simp [bgsVerifyClimbEdge6F]
  | k + 1, hk => by
    have hk6 : k < 6 := by omega
    unfold bgsVerifyClimbEdge6F
    rw [bgsVerifyClimbEdge6F_eq h skSeed treeIdx ri ow lf cw k (by omega), dif_pos hk6]
    dsimp only
    set d := 5 - k
    set cd := bgsC6 ⟨d, by omega⟩
    set myIdx := lf / 2 ^ k
    set sibIdx := myIdx ^^^ 1
    set nr := bgsNextRootsF h skSeed treeIdx ri.val
    have hd6 : 6 - k = d + 1 := by omega
    have hd6' : 6 - (k + 1) = d := by omega
    have hri : ri.val ≠ 7 := by omega
    have hdep : bgsDepth ri.val = 6 := by simp [bgsDepth, hri]
    have hcat : bgsCAt ri.val d = cd := by simp [bgsCAt, hri, show d < 7 by omega, cd]
    have hebd : unrankCw6 cw ⟨d, by omega⟩ ≤ cd := unrankCw6_bounds cw ⟨d, by omega⟩
    have hsib :
        bgsEdgeChainF h ri.val ow d sibIdx treeIdx
          (bgs6Edge129 cw (bgsSignRound6F h skSeed treeIdx ri ow lf cw) ⟨k, hk6⟩)
          (cd - unrankCw6 cw ⟨d, by omega⟩) (unrankCw6 cw ⟨d, by omega⟩) =
        bgsEdgeChainF h ri.val ow d sibIdx treeIdx (bgsOwnerNodeF h skSeed treeIdx ri.val ow nr (d + 1) sibIdx) 0 cd := by
      rw [bgs6Edge129_sign]
      simpa only [Nat.zero_add, Nat.sub_add_cancel hebd] using
        bgsEdgeChainF_add h ri.val ow d sibIdx treeIdx
          (bgsOwnerNodeF h skSeed treeIdx ri.val ow nr (d + 1) sibIdx)
          0 (cd - unrankCw6 cw ⟨d, by omega⟩) (unrankCw6 cw ⟨d, by omega⟩)
    rw [hd6, hsib, hd6']
    have hdiv : lf / 2 ^ (k + 1) = myIdx / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hdiv]
    have hrhs : bgsOwnerNodeF h skSeed treeIdx ri.val ow nr d (myIdx / 2) =
        (let ans := h (reqBgsMerge ri.val ow d (myIdx / 2) treeIdx
          (bgsEdgeChainF h ri.val ow d (2 * (myIdx / 2)) treeIdx
            (bgsOwnerNodeF h skSeed treeIdx ri.val ow nr (d + 1) (2 * (myIdx / 2))) 0 cd)
          (bgsEdgeChainF h ri.val ow d (2 * (myIdx / 2) + 1) treeIdx
            (bgsOwnerNodeF h skSeed treeIdx ri.val ow nr (d + 1) (2 * (myIdx / 2) + 1)) 0 cd))
         if ri.val ≠ 0 ∧ d = 0 ∧ myIdx / 2 = 0 then loNode129 ans else node128To129 (loNode ans)) := by
      rw [bgsOwnerNodeF]
      simp only [hdep, show ¬ (d = 6) by omega, show d < 6 by omega, ↓reduceDIte]
      rw [hcat]
    rw [hrhs]
    have hl : 2 * (myIdx / 2) = if myIdx % 2 = 0 then myIdx else sibIdx := (pair_left_eq myIdx).symm
    have hr : 2 * (myIdx / 2) + 1 = if myIdx % 2 = 0 then sibIdx else myIdx := (pair_right_eq myIdx).symm
    by_cases hm : myIdx % 2 = 0
    · rw [if_pos hm] at hl hr; rw [if_pos hm, if_pos hm, hr, hl]
    · rw [if_neg hm] at hl hr; rw [if_neg hm, if_neg hm, hr, hl]

private theorem bgsVerifyClimbEdge5F_eq (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ow lf : Nat) (cw : Fin 3404) :
    ∀ k ≤ 5,
      bgsVerifyClimbEdge5F h treeIdx ow lf cw
        (bgsSignRound5F h skSeed treeIdx ow lf cw)
        (bgsOwnerNodeF h skSeed treeIdx 7 ow (bgsNextRootsF h skSeed treeIdx 7) 5 lf) k =
      bgsOwnerNodeF h skSeed treeIdx 7 ow (bgsNextRootsF h skSeed treeIdx 7) (5 - k) (lf / 2 ^ k)
  | 0, _ => by simp [bgsVerifyClimbEdge5F]
  | k + 1, hk => by
    have hk5 : k < 5 := by omega
    unfold bgsVerifyClimbEdge5F
    rw [bgsVerifyClimbEdge5F_eq h skSeed treeIdx ow lf cw k (by omega), dif_pos hk5]
    dsimp only
    set d := 4 - k
    set cd := bgsC5 ⟨d, by omega⟩
    set myIdx := lf / 2 ^ k
    set sibIdx := myIdx ^^^ 1
    set nr := bgsNextRootsF h skSeed treeIdx 7
    have hd5 : 5 - k = d + 1 := by omega
    have hd5' : 5 - (k + 1) = d := by omega
    have hdep : bgsDepth 7 = 5 := rfl
    have hcat : bgsCAt 7 d = cd := by simp [bgsCAt, show d < 6 by omega, cd]
    have hebd : unrankCw5 cw ⟨d, by omega⟩ ≤ cd := unrankCw5_bounds cw ⟨d, by omega⟩
    have hsib :
        bgsEdgeChainF h 7 ow d sibIdx treeIdx
          (bgs5Edge129 cw (bgsSignRound5F h skSeed treeIdx ow lf cw) ⟨k, hk5⟩)
          (cd - unrankCw5 cw ⟨d, by omega⟩) (unrankCw5 cw ⟨d, by omega⟩) =
        bgsEdgeChainF h 7 ow d sibIdx treeIdx (bgsOwnerNodeF h skSeed treeIdx 7 ow nr (d + 1) sibIdx) 0 cd := by
      rw [bgs5Edge129_sign]
      simpa only [Nat.zero_add, Nat.sub_add_cancel hebd] using
        bgsEdgeChainF_add h 7 ow d sibIdx treeIdx
          (bgsOwnerNodeF h skSeed treeIdx 7 ow nr (d + 1) sibIdx)
          0 (cd - unrankCw5 cw ⟨d, by omega⟩) (unrankCw5 cw ⟨d, by omega⟩)
    rw [hd5, hsib, hd5']
    have hdiv : lf / 2 ^ (k + 1) = myIdx / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hdiv]
    have hrhs : bgsOwnerNodeF h skSeed treeIdx 7 ow nr d (myIdx / 2) =
        (let ans := h (reqBgsMerge 7 ow d (myIdx / 2) treeIdx
          (bgsEdgeChainF h 7 ow d (2 * (myIdx / 2)) treeIdx
            (bgsOwnerNodeF h skSeed treeIdx 7 ow nr (d + 1) (2 * (myIdx / 2))) 0 cd)
          (bgsEdgeChainF h 7 ow d (2 * (myIdx / 2) + 1) treeIdx
            (bgsOwnerNodeF h skSeed treeIdx 7 ow nr (d + 1) (2 * (myIdx / 2) + 1)) 0 cd))
         if (7 : Nat) ≠ 0 ∧ d = 0 ∧ myIdx / 2 = 0 then loNode129 ans else node128To129 (loNode ans)) := by
      rw [bgsOwnerNodeF]
      simp only [hdep, show ¬ (d = 5) by omega, show d < 5 by omega, ↓reduceDIte]
      rw [hcat]
    rw [hrhs]
    have hl : 2 * (myIdx / 2) = if myIdx % 2 = 0 then myIdx else sibIdx := (pair_left_eq myIdx).symm
    have hr : 2 * (myIdx / 2) + 1 = if myIdx % 2 = 0 then sibIdx else myIdx := (pair_right_eq myIdx).symm
    by_cases hm : myIdx % 2 = 0
    · rw [if_pos hm] at hl hr; rw [if_pos hm, if_pos hm, hr, hl]
    · rw [if_neg hm] at hl hr; rw [if_neg hm, if_neg hm, hr, hl]

private theorem bgsCAt_depth6 {r : Nat} (hr : r ≠ 7) : bgsCAt r (bgsDepth r) = 11 := by
  simp [bgsDepth, bgsCAt, hr, bgsC6]

private theorem bgsCAt_depth7 : bgsCAt 7 (bgsDepth 7) = 13 := by decide

theorem bgsVerifyRound6F_eq_of_lt (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ri : Fin 7) (ow lf : Nat) (hlf : lf < 64) (cw : Fin 6804) :
    bgsVerifyRound6F h treeIdx ri ow lf cw
      (bgsSignRound6F h skSeed treeIdx ri ow lf cw)
      (bgsNextRootsF h skSeed treeIdx ri.val lf) =
    bgsRoundRootF h skSeed treeIdx ri.val ow := by
  unfold bgsVerifyRound6F
  dsimp only
  have he6 : unrankCw6 cw ⟨6, by decide⟩ ≤ 11 := unrankCw6_bounds cw ⟨6, by decide⟩
  have hg11 :
      bgsGuardChainF h ri.val ow lf treeIdx
        (bgs6Guard129 cw (bgsSignRound6F h skSeed treeIdx ri ow lf cw))
        (11 - unrankCw6 cw ⟨6, by decide⟩) (unrankCw6 cw ⟨6, by decide⟩) =
      bgsGuardChainF h ri.val ow lf treeIdx (bgsSkLeafF h skSeed treeIdx ri.val ow lf) 0 11 := by
    rw [bgs6Guard129_sign]
    simpa only [Nat.zero_add, Nat.sub_add_cancel he6] using
      bgsGuardChainF_add h ri.val ow lf treeIdx (bgsSkLeafF h skSeed treeIdx ri.val ow lf)
        0 (11 - unrankCw6 cw ⟨6, by decide⟩) (unrankCw6 cw ⟨6, by decide⟩)
  rw [hg11]
  have hri : ri.val ≠ 7 := by omega
  have hleaf :
      node128To129 (loNode (h (reqBgsLeaf ri.val ow lf treeIdx
        (bgsGuardChainF h ri.val ow lf treeIdx (bgsSkLeafF h skSeed treeIdx ri.val ow lf) 0 11)
        (bgsNextRootsF h skSeed treeIdx ri.val lf)))) =
      bgsOwnerNodeF h skSeed treeIdx ri.val ow (bgsNextRootsF h skSeed treeIdx ri.val) 6 lf := by
    rw [bgsOwnerNodeF]
    have hdep : bgsDepth ri.val = 6 := by simp [bgsDepth, hri]
    simp only [hdep, ↓reduceDIte]
    rw [bgsCAt_depth6 hri]
  rw [hleaf, bgsVerifyClimbEdge6F_eq h skSeed treeIdx ri ow lf cw 6 (le_refl _)]
  rw [Nat.div_eq_of_lt (show lf < 2 ^ 6 from hlf), Nat.sub_self, ← bgsRoundRootF_eq]

theorem bgsVerifyRound5F_eq_of_lt (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (ow lf : Nat) (hlf : lf < 32) (cw : Fin 3404) :
    bgsVerifyRound5F h treeIdx ow lf cw
      (bgsSignRound5F h skSeed treeIdx ow lf cw)
      (bgsNextRootsF h skSeed treeIdx 7 lf) =
    bgsRoundRootF h skSeed treeIdx 7 ow := by
  unfold bgsVerifyRound5F
  dsimp only
  have he5 : unrankCw5 cw ⟨5, by decide⟩ ≤ 13 := unrankCw5_bounds cw ⟨5, by decide⟩
  have hg13 :
      bgsGuardChainF h 7 ow lf treeIdx
        (bgs5Guard129 cw (bgsSignRound5F h skSeed treeIdx ow lf cw))
        (13 - unrankCw5 cw ⟨5, by decide⟩) (unrankCw5 cw ⟨5, by decide⟩) =
      bgsGuardChainF h 7 ow lf treeIdx (bgsSkLeafF h skSeed treeIdx 7 ow lf) 0 13 := by
    rw [bgs5Guard129_sign]
    simpa only [Nat.zero_add, Nat.sub_add_cancel he5] using
      bgsGuardChainF_add h 7 ow lf treeIdx (bgsSkLeafF h skSeed treeIdx 7 ow lf)
        0 (13 - unrankCw5 cw ⟨5, by decide⟩) (unrankCw5 cw ⟨5, by decide⟩)
  rw [hg13]
  have hleaf :
      node128To129 (loNode (h (reqBgsLeaf 7 ow lf treeIdx
        (bgsGuardChainF h 7 ow lf treeIdx (bgsSkLeafF h skSeed treeIdx 7 ow lf) 0 13)
        (bgsNextRootsF h skSeed treeIdx 7 lf)))) =
      bgsOwnerNodeF h skSeed treeIdx 7 ow (bgsNextRootsF h skSeed treeIdx 7) 5 lf := by
    rw [bgsOwnerNodeF]
    have hdep : bgsDepth 7 = 5 := rfl
    simp only [hdep, ↓reduceDIte]
    rw [bgsCAt_depth7]
  rw [hleaf, bgsVerifyClimbEdge5F_eq h skSeed treeIdx ow lf cw 5 (le_refl _)]
  rw [Nat.div_eq_of_lt (show lf < 2 ^ 5 from hlf), Nat.sub_self, ← bgsRoundRootF_eq]

private theorem bgsVerifyTopClimbF_eq (h : Hash) (skSeed : Node) (treeIdx : BitVec 64)
    (uIdx : Nat) (hu : uIdx < 16) :
    ∀ k ≤ 4,
      bgsVerifyTopClimbF h treeIdx uIdx (bgsSignUPathF h skSeed treeIdx uIdx)
        (node129To128 (bgsRoundRootF h skSeed treeIdx 0 uIdx)) k =
      bgsTopNodeF h skSeed treeIdx (4 - k) (uIdx / 2 ^ k)
  | 0, _ => by simp [bgsVerifyTopClimbF, bgsTopNodeF]
  | k + 1, hk => by
    have hk4 : k < 4 := by omega
    unfold bgsVerifyTopClimbF
    rw [bgsVerifyTopClimbF_eq h skSeed treeIdx uIdx hu k (by omega), dif_pos hk4]
    dsimp only
    set lvl := 3 - k
    set idx := uIdx / 2 ^ k
    have h4k : 4 - k = lvl + 1 := by omega
    have h4k' : 4 - (k + 1) = lvl := by omega
    have hlt4 : lvl < 4 := by omega
    have hdiv : uIdx / 2 ^ (k + 1) = idx / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [h4k, h4k', hdiv]
    have hrhs : bgsTopNodeF h skSeed treeIdx lvl (idx / 2) =
        loNode (h (reqBgsTopMerge lvl (idx / 2) treeIdx
          (bgsTopNodeF h skSeed treeIdx (lvl + 1) (2 * (idx / 2)))
          (bgsTopNodeF h skSeed treeIdx (lvl + 1) (2 * (idx / 2) + 1)))) := by
      rw [bgsTopNodeF]
      · simp only [hlt4, ↓reduceIte]
      · omega
    rw [hrhs]
    simp only [bgsSignUPathF]
    have hl : 2 * (idx / 2) = if idx % 2 = 0 then idx else idx ^^^ 1 := (pair_left_eq idx).symm
    have hr : 2 * (idx / 2) + 1 = if idx % 2 = 0 then idx ^^^ 1 else idx := (pair_right_eq idx).symm
    by_cases hm : idx % 2 = 0
    · rw [if_pos hm] at hl hr; rw [if_pos hm, if_pos hm, hr, hl]
    · rw [if_neg hm] at hl hr; rw [if_neg hm, if_neg hm, hr, hl]

private theorem div_pow_lt_xmssLevelCount (N lf : Nat) (hlf : lf < N) :
    ∀ k, lf / 2 ^ k < xmssLevelCount N k
  | 0 => by simpa [xmssLevelCount] using hlf
  | k + 1 => by
    have ih := div_pow_lt_xmssLevelCount N lf hlf k
    rw [xmssLevelCount_succ_right, pow_succ, ← Nat.div_div_eq_div_mul]
    omega

private theorem xmssClimbOptF_eq (h : Hash) (skSeed : Node) (layer : Fin 4) (htTree : BitVec 64)
    (lf : Nat) (hlf : lf < htN layer) :
    ∀ k ≤ htH layer,
      xmssClimbOptF h layer htTree lf (wotsLeafRootF h skSeed layer htTree lf)
        (xmssAuthF h skSeed layer htTree lf) k =
      some (xmssNodeF h skSeed layer htTree k (lf / 2 ^ k))
  | 0, _ => by simp [xmssClimbOptF, xmssNodeF]
  | k + 1, hk => by
    have hkl : k < htH layer := by omega
    unfold xmssClimbOptF
    rw [xmssClimbOptF_eq h skSeed layer htTree lf hlf k (by omega)]
    simp only [Bind.bind, Option.bind, dif_pos hkl]
    set idx := lf / 2 ^ k
    set sibIdx := idx ^^^ 1
    set cnt := xmssLevelCount (htN layer) k
    have hidx_lt : idx < cnt := div_pow_lt_xmssLevelCount (htN layer) lf hlf k
    have hdiv : lf / 2 ^ (k + 1) = idx / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hdiv]
    conv_rhs => rw [xmssNodeF]
    dsimp only [xmssAuthF]
    have hxor := nat_xor_one idx
    by_cases hsib : sibIdx < cnt
    · rw [if_pos hsib, if_pos hsib]
      have hpair : 2 * (idx / 2) + 1 < cnt := by
        have hr := pair_right_eq idx
        by_cases hm : idx % 2 = 0 <;> (simp only [hm, ↓reduceIte] at hr; omega)
      rw [if_pos hpair]
      have hl : 2 * (idx / 2) = if idx % 2 = 0 then idx else sibIdx := (pair_left_eq idx).symm
      have hr : 2 * (idx / 2) + 1 = if idx % 2 = 0 then sibIdx else idx := (pair_right_eq idx).symm
      by_cases hm : idx % 2 = 0
      · rw [if_pos hm] at hl hr; rw [if_pos hm, if_pos hm, hr, hl]
      · rw [if_neg hm] at hl hr; rw [if_neg hm, if_neg hm, hr, hl]
    · have hsib' : ¬ (lf / 2 ^ k ^^^ 1 < xmssLevelCount (htN layer) k) := hsib
      simp only [hsib, hsib', ↓reduceIte]
      have hnotpair : ¬ (2 * (idx / 2) + 1 < cnt) := by
        by_cases hm : idx % 2 = 0 <;> (simp only [hm, ↓reduceIte] at hxor; omega)
      have heven : 2 * (idx / 2) = idx := by
        by_cases hm : idx % 2 = 0 <;> (simp only [hm, ↓reduceIte] at hxor; omega)
      rw [if_neg hnotpair, heven]

private theorem v3VerifyHtLayerF_sign (h : Hash) (skSeed : Node) (treeIdx : Fin HT_TOTAL_TREES)
    (l : Fin 4) (cur : Node) (lsig : HtLayerSig l) (root : Node)
    (hs : v3SignHtLayerF h skSeed treeIdx.val l cur = some (lsig, root)) :
    v3VerifyHtLayerF h treeIdx.val l lsig cur = some root := by
  unfold v3SignHtLayerF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  cases hfc : findWotsCtrF h l (htLeafIdx treeIdx.val l) (htTreeAddr treeIdx.val l) cur with
  | none => rw [hfc] at hs; simp at hs
  | some ctr =>
    rw [hfc] at hs
    dsimp only at hs
    injection hs with hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    have hspec := findCtrAux_spec _ (htGm l + 1) 0 ctr hfc
    have hctr_lt : ctr < 2 ^ htCtrBits l := by
      have hgm : htGm l + 1 < 2 ^ htCtrBits l := by fin_cases l <;> decide
      omega
    unfold v3VerifyHtLayerF
    dsimp only
    have hctreq : (BitVec.ofNat (htCtrBits l) ctr).toNat = ctr := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr_lt]
    rw [hctreq, hspec.1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set ans := h (reqWotsDigest l.val (htLeafIdx treeIdx.val l) ctr (htTreeAddr treeIdx.val l) cur)
    set lo := wotsLoMask (ans.extractLsb' 0 64)
    set hi := ans.extractLsb' 64 64
    have hacc : wotsAccept l lo hi = true := by
      have hw := hspec.1
      unfold wotsAnswer at hw
      simp only [Bool.and_eq_true] at hw
      exact hw.2
    have hcap : wideTotal (wotsSlotWide l lo hi) ≤ htMaxOdd l := wideTotal_wotsSlotWide_le l lo hi hacc
    have hcan : (packWideBits (htMaxOdd l) (wotsSlotWide l lo hi)
        (fun c => (wotsChainF h l (htLeafIdx treeIdx.val l) c.val (htTreeAddr treeIdx.val l)
          (wotsSkF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l) c.val)
          0 (extractDigit l lo hi c)).2.2)).toNat < 2 ^ wideTotal (wotsSlotWide l lo hi) :=
      packWideBits_lt _ _ hcap
    rw [decide_eq_true hcan]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hwots129 : ∀ c : Fin (htL l),
        wotsSig129 l lo hi
          { wots := fun c => node129To128 (wotsChainF h l (htLeafIdx treeIdx.val l) c.val (htTreeAddr treeIdx.val l)
              (wotsSkF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l) c.val)
              0 (extractDigit l lo hi c))
            auth := xmssAuthF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l)
            hi := packWideBits (htMaxOdd l) (wotsSlotWide l lo hi) (fun c =>
              (wotsChainF h l (htLeafIdx treeIdx.val l) c.val (htTreeAddr treeIdx.val l)
                (wotsSkF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l) c.val)
                0 (extractDigit l lo hi c)).2.2)
            ctr := BitVec.ofNat (htCtrBits l) ctr } c =
        wotsChainF h l (htLeafIdx treeIdx.val l) c.val (htTreeAddr treeIdx.val l)
          (wotsSkF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l) c.val)
          0 (extractDigit l lo hi c) := by
      intro c
      unfold wotsSig129
      dsimp only
      refine Prod.ext rfl (Prod.ext rfl ?_)
      by_cases hw : wotsSlotWide l lo hi c = true
      · exact unpackWideBit_packWideBits _ _ hcap c hw
      · unfold unpackWideBit
        rw [if_neg hw]
        have hev : extractDigit l lo hi c % 2 = 0 := by
          unfold wotsSlotWide wotsStepWide at hw
          simp only [decide_eq_true_eq] at hw; omega
        exact (wotsChainF_top_even h l _ c.val _ _ (wotsSkF_top ..) _ hev).symm
    have hends :
        (fun c : Fin (htL l) =>
          let d := extractDigit l lo hi c
          wotsChainF h l (htLeafIdx treeIdx.val l) c.val (htTreeAddr treeIdx.val l)
            (wotsSig129 l lo hi
              { wots := fun c => node129To128 (wotsChainF h l (htLeafIdx treeIdx.val l) c.val (htTreeAddr treeIdx.val l)
                  (wotsSkF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l) c.val)
                  0 (extractDigit l lo hi c))
                auth := xmssAuthF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l)
                hi := packWideBits (htMaxOdd l) (wotsSlotWide l lo hi) (fun c =>
                  (wotsChainF h l (htLeafIdx treeIdx.val l) c.val (htTreeAddr treeIdx.val l)
                    (wotsSkF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l) c.val)
                    0 (extractDigit l lo hi c)).2.2)
                ctr := BitVec.ofNat (htCtrBits l) ctr } c)
            d (htW l - 1 - d)) =
        (fun c : Fin (htL l) =>
          wotsChainF h l (htLeafIdx treeIdx.val l) c.val (htTreeAddr treeIdx.val l)
            (wotsSkF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l) c.val) 0 (htW l - 1)) := by
      funext c
      dsimp only
      rw [hwots129 c]
      have hle : extractDigit l lo hi c ≤ htW l - 1 := extractDigit_le_w_sub_one l lo hi c
      simpa only [Nat.zero_add, Nat.add_sub_cancel' hle] using
        wotsChainF_add h l (htLeafIdx treeIdx.val l) c.val (htTreeAddr treeIdx.val l)
          (wotsSkF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l) c.val)
          0 (extractDigit l lo hi c) (htW l - 1 - extractDigit l lo hi c)
    rw [hends]
    have hlf_lt : htLeafIdx treeIdx.val l < htN l := htLeafIdx_lt_htN treeIdx l
    change xmssClimbOptF h l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l)
      (wotsLeafRootF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l))
      (xmssAuthF h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l)) (htH l) =
      some (xmssRootF h skSeed l (htTreeAddr treeIdx.val l))
    rw [xmssClimbOptF_eq h skSeed l (htTreeAddr treeIdx.val l) (htLeafIdx treeIdx.val l) hlf_lt (htH l) (le_refl _)]
    have hlf_pow : htLeafIdx treeIdx.val l < 2 ^ htH l := lt_of_lt_of_le hlf_lt (htN_le_pow l)
    rw [Nat.div_eq_of_lt hlf_pow]
    rfl

/-- Deterministic correctness: whenever `v3SignStructF h sk msg = some sig`,
`v3VerifyStructF h msg (v3KeygenF h sk) sig = true`. -/
theorem v3_correct_det (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : v3SignStructF h sk msg = some sig) :
    v3VerifyStructF h msg (v3KeygenF h sk) sig = true := by
  unfold v3SignStructF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  set skSeed := skSeedOf sk
  set skPrf := skPrfOf sk
  set r := saltNode (h (reqPrfMsg skPrf msg))
  cases hfc : findFtsCtrF h r msg with
  | none => rw [hfc] at hs; simp at hs
  | some ctrFts =>
    rw [hfc] at hs; dsimp only at hs
    have hfts_spec := findCtrAux_spec _ (BGS_GM + 1) 0 ctrFts hfc
    have hfts_lt : ctrFts < 2 ^ 26 := by unfold BGS_GM at hfts_spec; omega
    set dec := decodeHMsg (h (reqHMsg ctrFts r msg))
    set tIdx := BitVec.ofNat 64 dec.treeIdx.val
    set rBgs := bgsRootF h skSeed tIdx
    cases h0 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨0, by decide⟩ rBgs with
    | none => rw [h0] at hs; simp at hs
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩
      rw [h0] at hs; dsimp only at hs
      cases h1 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨1, by decide⟩ r0 with
      | none => rw [h1] at hs; simp at hs
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩
        rw [h1] at hs; dsimp only at hs
        cases h2 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨2, by decide⟩ r1 with
        | none => rw [h2] at hs; simp at hs
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩
          rw [h2] at hs; dsimp only at hs
          cases h3 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨3, by decide⟩ r2 with
          | none => rw [h3] at hs; simp at hs
          | some p3 =>
            rcases p3 with ⟨ls3, r3⟩
            rw [h3] at hs; dsimp only at hs
            injection hs with hsig
            subst hsig
            unfold v3VerifyStructF
            dsimp only
            have hctreq : (BitVec.ofNat 26 ctrFts).toNat = ctrFts := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfts_lt]
            rw [hctreq, hfts_spec.1]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hcan : bgsCanonical dec
                (fun ri =>
                  let ow := if h0' : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val
                  bgsSignRound6F h skSeed tIdx ri ow (dec.leaves6 ri).val (dec.cws6 ri))
                (bgsSignRound5F h skSeed tIdx (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.cw7) = true := by
              unfold bgsCanonical
              rw [decide_eq_true_iff]
              refine ⟨fun ri => ?_, ?_⟩
              · exact packWideBits_lt _ _ (wideTotal_bgs6SlotWide (dec.cws6 ri))
              · exact packWideBits_lt _ _ (wideTotal_bgs5SlotWide dec.cw7)
            rw [hcan]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hbgs : bgsVerifyF h dec (bgsSignUPathF h skSeed tIdx dec.uIdx.val)
                (fun ri =>
                  let ow := if h0' : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val
                  bgsSignRound6F h skSeed tIdx ri ow (dec.leaves6 ri).val (dec.cws6 ri))
                (bgsSignRound5F h skSeed tIdx (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.cw7) = rBgs := by
              unfold bgsVerifyF
              have hrounds : ∀ k ≤ 8,
                  bgsVerifyRoundsF h dec
                    (fun ri =>
                      let ow := if h0' : ri.val = 0 then dec.uIdx.val else (dec.leaves6 ⟨ri.val - 1, by omega⟩).val
                      bgsSignRound6F h skSeed tIdx ri ow (dec.leaves6 ri).val (dec.cws6 ri))
                    (bgsSignRound5F h skSeed tIdx (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.cw7) k =
                  if hk : k = 0 then (0#64, 0#64, 0#1)
                  else bgsRoundRootF h skSeed tIdx (8 - k)
                    (if h8 : 8 - k = 0 then dec.uIdx.val else (dec.leaves6 ⟨8 - k - 1, by omega⟩).val) := by
                intro k
                induction k with
                | zero => intro _; simp [bgsVerifyRoundsF]
                | succ k ih =>
                  intro hk
                  have hk8 : k < 8 := by omega
                  unfold bgsVerifyRoundsF
                  rw [ih (by omega)]
                  by_cases hk0 : k = 0
                  · subst hk0
                    simp only [↓reduceDIte, show ¬ (1 = 0) by decide, show 8 - 1 = 7 by decide,
                      show ¬ (7 = 0) by decide]
                    exact bgsVerifyRound5F_eq_of_lt h skSeed tIdx
                      (dec.leaves6 ⟨6, by decide⟩).val dec.leaf7.val dec.leaf7.isLt dec.cw7
                  · simp only [hk0, hk8, ↓reduceDIte, show ¬ (k + 1 = 0) by omega,
                      show 8 - (k + 1) = 7 - k by omega]
                    have hnr :
                        bgsRoundRootF h skSeed tIdx (8 - k)
                          (if h8 : 8 - k = 0 then dec.uIdx.val else (dec.leaves6 ⟨8 - k - 1, by omega⟩).val) =
                        bgsNextRootsF h skSeed tIdx (7 - k) (dec.leaves6 ⟨7 - k, by omega⟩).val := by
                      unfold bgsNextRootsF
                      have hlt7 : 7 - k < 7 := by omega
                      have hne8 : ¬ (8 - k = 0) := by omega
                      simp only [hlt7, hne8, ↓reduceDIte, ↓reduceIte]
                      have heq1 : 8 - k = 7 - k + 1 := by omega
                      have heq2 : (⟨8 - k - 1, by omega⟩ : Fin 7) = ⟨7 - k, by omega⟩ := Fin.ext (by dsimp; omega)
                      rw [heq2, heq1]
                    rw [hnr]
                    exact bgsVerifyRound6F_eq_of_lt h skSeed tIdx ⟨7 - k, by omega⟩ _
                      (dec.leaves6 ⟨7 - k, by omega⟩).val (dec.leaves6 _).isLt (dec.cws6 ⟨7 - k, by omega⟩)
              rw [hrounds 8 (le_refl _)]
              simp only [show ¬ (8 = 0) by decide, Nat.sub_self, ↓reduceDIte]
              rw [bgsVerifyTopClimbF_eq h skSeed tIdx dec.uIdx.val dec.uIdx.isLt 4 (le_refl _)]
              have hdiv16 : dec.uIdx.val / 2 ^ 4 = 0 := Nat.div_eq_of_lt (show dec.uIdx.val < 2 ^ 4 from dec.uIdx.isLt)
              rw [hdiv16, Nat.sub_self]
              rfl
            rw [hbgs]
            rw [v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨0, by decide⟩ rBgs ls0 r0 h0]; dsimp only
            rw [v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨1, by decide⟩ r0 ls1 r1 h1]; dsimp only
            rw [v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨2, by decide⟩ r1 ls2 r2 h2]; dsimp only
            rw [v3VerifyHtLayerF_sign h skSeed dec.treeIdx ⟨3, by decide⟩ r2 ls3 r3 h3]; dsimp only
            have hr3 : r3 = xmssRootF h skSeed ⟨3, by decide⟩ 0#64 := by
              unfold v3SignHtLayerF at h3
              dsimp only [Bind.bind, Option.bind, Pure.pure] at h3
              cases hfc3 : findWotsCtrF h ⟨3, by decide⟩ (htLeafIdx dec.treeIdx.val ⟨3, by decide⟩)
                  (htTreeAddr dec.treeIdx.val ⟨3, by decide⟩) r2 with
              | none => rw [hfc3] at h3; simp at h3
              | some c3 =>
                rw [hfc3] at h3; dsimp only at h3
                injection h3 with hp3
                rw [← (Prod.mk.inj hp3).2]
                congr 1
                unfold htTreeAddr layerShift htH
                have hlt37 : dec.treeIdx.val < 2 ^ 37 :=
                  lt_of_lt_of_le dec.treeIdx.isLt (by unfold HT_TOTAL_TREES; decide)
                have hdiv0 : dec.treeIdx.val / 2 ^ (28 + 9) = 0 := Nat.div_eq_of_lt hlt37
                rw [hdiv0]
            rw [hr3, v3KeygenF, unpackNode16_packNode16]
            simp [skSeed]

end ShrincsGolfCandidate.V3.Spec

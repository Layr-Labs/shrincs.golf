import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTLocal2899
import Mathlib.Data.List.GetD

/-!
# EXT-16 · `GTKernel2899`: kernel evaluation of the guard-top excess numerator `Num(n)`

`GTLocal2899.numGT_eq_KD` writes `Num(n)` as a sum over EXT-4's packed codeword table `KD` of `tkD n (dKD x)`,
an inclusion–exclusion sum over the `32` edge subsets `U ⊆ Fin 5` of counts over EXT-4's `keptList`.
This file evaluates it on EXT-4's spread bitsets (`tbLit`, `bitsOf`, `pop`; their semantics are EXT-4's
`BTab.P_eq`, `BTab.Q_eq`, `bitsOf_land`, `pop_bitsOf`):

* `M5L d` : the `32` masks `[∀ j ∈ U, digit j < d j]`, built by doubling (`31` ANDs per target), in the order of
  the explicit subset list `U5L` (`M5L_eq`);
* `tkKm n d` : the same inclusion–exclusion sum, with the prefix subsets `U ∩ [0, j)` read off by index `m % 2^j`;
* `tkD_eq_tkKm`, `numGT_eq_numKm` : equality with the definitions of `GTLocal2899`.

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext16

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899
open scoped BigOperators

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false

/-! ### 1. Bitset semantics -/

theorem bitsOf_congr' {l : List Nat} {p p' : Nat → Bool} (h : ∀ r ∈ l, (p r = true ↔ p' r = true)) :
    BgsLocal.bitsOf l p = BgsLocal.bitsOf l p' := by
  unfold BgsLocal.bitsOf
  rw [List.map_congr_left (fun r hr => by rw [Bool.eq_iff_iff.mpr (h r hr)])]

/-- `[digit j < c]` (threshold clamped at `10`; digits are `≤ 9`). -/
def Pk (j c : Nat) : Nat := BgsLocal.tbLit.P j (min c 10)

theorem Pk_eq (j c : Nat) (hj : j < 7) :
    Pk j c = BgsLocal.bitsOf BgsLocal.keptList (fun r => decide (BgsLocal.digNat r j < c)) := by
  unfold Pk
  rw [BgsLocal.BTab.P_eq BgsLocal.tbLit_valid hj (Nat.min_le_right _ _)]
  refine bitsOf_congr' fun r _ => ?_
  have := BgsLocal.digNat_le r j
  simp only [decide_eq_true_eq]
  constructor <;> intro h <;> omega

/-- `[digit 5 = 7]`. -/
def Qk57 : Nat := BgsLocal.tbLit.Q 5 7

theorem Qk57_eq : Qk57 = BgsLocal.bitsOf BgsLocal.keptList (fun r => decide (BgsLocal.digNat r 5 = 7)) := by
  unfold Qk57
  exact BgsLocal.BTab.Q_eq BgsLocal.tbLit_valid (by decide) (by decide)

/-- `[∀ j ∈ U, digit j < d j]` as a set of kept codewords. -/
def mk (d : Nat → Nat) (U : Finset (Fin 5)) : Nat :=
  BgsLocal.bitsOf BgsLocal.keptList (fun r => decide (∀ j ∈ U, BgsLocal.digNat r j.val < d j.val))

theorem mk_empty (d : Nat → Nat) : mk d ∅ = BgsLocal.tbLit.ones := by
  rw [BgsLocal.tbLit_valid.1]
  unfold mk
  exact bitsOf_congr' fun r _ => by simp

theorem mk_insert (d : Nat → Nat) (U : Finset (Fin 5)) (j : Nat) (hj : j < 5) :
    mk d (insert ⟨j, hj⟩ U) = mk d U &&& Pk j (d j) := by
  rw [Pk_eq _ _ (by omega)]
  unfold mk
  rw [BgsLocal.bitsOf_land]
  refine bitsOf_congr' fun r _ => ?_
  simp only [Finset.forall_mem_insert, Bool.and_eq_true, decide_eq_true_eq]
  exact and_comm

theorem keptList_short : BgsLocal.keptList.length < 16383 := by
  rw [BgsLocal.keptList_length]; decide

/-! ### 2. Counts as `pop` of masks -/

theorem cntF7_mk (d : Nat → Nat) (U : Finset (Fin 5)) : cntF7 d U = BgsLocal.pop (mk d U &&& Qk57) := by
  unfold mk
  rw [Qk57_eq, BgsLocal.bitsOf_land, BgsLocal.pop_bitsOf _ _ keptList_short]
  unfold cntF7
  apply List.countP_congr
  intro r _
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact and_comm

theorem cntA_map_mk (d : Nat → Nat) (W : Finset (Fin 5)) : cntA d (W.map e5emb) = BgsLocal.pop (mk d W) := by
  unfold mk
  rw [BgsLocal.pop_bitsOf _ _ keptList_short]
  unfold cntA
  apply List.countP_congr
  intro r _
  simp only [decide_eq_true_eq, Finset.forall_mem_map]
  rfl

/-! ### 3. The `32` edge subsets in doubling order -/

def dblU (j : Nat) (hj : j < 5) (L : List (Finset (Fin 5))) : List (Finset (Fin 5)) :=
  L ++ L.map (insert ⟨j, hj⟩)

def U5L : List (Finset (Fin 5)) :=
  dblU 4 (by decide) (dblU 3 (by decide) (dblU 2 (by decide) (dblU 1 (by decide) (dblU 0 (by decide) [∅]))))

def dblN (P : Nat) (l : List Nat) : List Nat := l ++ l.map (fun M => M &&& P)

/-- The `32` masks, by doubling. -/
def M5L (d : Nat → Nat) : List Nat :=
  dblN (Pk 4 (d 4)) (dblN (Pk 3 (d 3)) (dblN (Pk 2 (d 2)) (dblN (Pk 1 (d 1))
    (dblN (Pk 0 (d 0)) [BgsLocal.tbLit.ones]))))

theorem dbl_map (d : Nat → Nat) (j : Nat) (hj : j < 5) (L : List (Finset (Fin 5))) :
    dblN (Pk j (d j)) (L.map (mk d)) = (dblU j hj L).map (mk d) := by
  unfold dblN dblU
  rw [List.map_append, List.map_map, List.map_map, Function.comp_def, Function.comp_def]
  exact congrArg (List.map (mk d) L ++ ·)
    (List.map_congr_left (fun U _ => (mk_insert d U j hj).symm))

theorem M5L_eq (d : Nat → Nat) : M5L d = U5L.map (mk d) := by
  unfold M5L U5L
  rw [show [BgsLocal.tbLit.ones] = [(∅ : Finset (Fin 5))].map (mk d) by rw [List.map_singleton, mk_empty]]
  rw [dbl_map d 0 (by decide), dbl_map d 1 (by decide), dbl_map d 2 (by decide), dbl_map d 3 (by decide),
    dbl_map d 4 (by decide)]

theorem U5L_length : U5L.length = 32 := by decide

theorem U5L_nodup : U5L.Nodup := by decide

theorem U5L_complete : ∀ U : Finset (Fin 5), U ∈ U5L := by decide

theorem U5L_range : U5L = (List.range 32).map (fun m => U5L.getD m ∅) := by decide

/-- Edge `j` is in the subset `U5L[m]` iff bit `j` of `m` is set. -/
theorem U5L_mem : ∀ m < 32, ∀ j : Fin 6,
    ((⟨j.val, by omega⟩ : Fin 7) ∈ (U5L.getD m ∅).map e5emb ↔ (j.val < 5 ∧ m.testBit j.val = true)) := by
  decide

/-- The prefix `U ∩ [0, j)` of `U5L[m]` is `U5L[m % 2^j]`. -/
theorem U5L_prefix : ∀ m < 32, ∀ j : Fin 6,
    ((U5L.getD m ∅).map e5emb).filter (fun i : Fin 7 => i.val < j.val) =
      (U5L.getD (m % 2 ^ j.val) ∅).map e5emb := by
  decide

theorem sum_U5 (f : Finset (Fin 5) → Int) :
    ∑ U : Finset (Fin 5), f U = ∑ m ∈ Finset.range 32, f (U5L.getD m ∅) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 5))) = U5L.toFinset := by
    ext U; simp only [Finset.mem_univ, List.mem_toFinset, U5L_complete U]
  rw [huniv, List.sum_toFinset f U5L_nodup]
  conv_lhs => rw [U5L_range]
  rw [List.map_map, sum_range_list]
  rfl

theorem M5L_getD (d : Nat → Nat) (m : Nat) :
    (M5L d).getD m BgsLocal.tbLit.ones = mk d (U5L.getD m ∅) := by
  rw [M5L_eq, ← mk_empty d, List.getD_map]

/-! ### 4. The kernel term and its equality with `tkD` -/

/-- `D(U5L[m])` from the `pop`s of the prefix masks. -/
def dK (d : Nat → Nat) (m : Nat) : Nat :=
  ∑ j ∈ Finset.range 6, if j < 5 ∧ m.testBit j = true then 0
    else 2 ^ (5 - j) * BgsLocal.pop ((M5L d).getD (m % 2 ^ j) BgsLocal.tbLit.ones)

/-- `F7(U5L[m])`. -/
def fK (d : Nat → Nat) (m : Nat) : Nat := BgsLocal.pop ((M5L d).getD m BgsLocal.tbLit.ones &&& Qk57)

/-- `(-1)^|U5L[m]|`. -/
def sgnK (m : Nat) : Int := (-1 : Int) ^ (U5L.getD m ∅).card

/-- The kernel inclusion–exclusion term. -/
def tkKm (n : Nat) (d : Nat → Nat) : Int :=
  if d 6 = 0 then ∑ m ∈ Finset.range 32, sgnK m * ((fK d m : Int) * (dK d m : Int) ^ (n - 1)) else 0

theorem cntD_m (d : Nat → Nat) {m : Nat} (hm : m < 32) :
    cntD d ((U5L.getD m ∅).map e5emb) = dK d m := by
  unfold cntD dK
  rw [← Fin.sum_univ_eq_sum_range (fun j => if j < 5 ∧ m.testBit j = true then 0
    else 2 ^ (5 - j) * BgsLocal.pop ((M5L d).getD (m % 2 ^ j) BgsLocal.tbLit.ones)) 6]
  apply Finset.sum_congr rfl
  intro j _
  have hmem := U5L_mem m hm j
  by_cases h : j.val < 5 ∧ m.testBit j.val = true
  · rw [if_pos (hmem.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hmem.mp h')), if_neg h, U5L_prefix m hm j, cntA_map_mk, M5L_getD]

theorem tkD_eq_tkKm (n : Nat) (d : Nat → Nat) : tkD n d = tkKm n d := by
  unfold tkD tkKm
  by_cases h6 : d 6 = 0
  · rw [if_pos h6, if_pos h6, sum_U5]
    apply Finset.sum_congr rfl
    intro m hm
    have hm32 := Finset.mem_range.mp hm
    unfold sgnK fK
    rw [cntD_m d hm32, cntF7_mk, M5L_getD]
  · rw [if_neg h6, if_neg h6]

/-- Kernel-evaluable `Num(n)` on a sublist of `KD`. -/
def numKm (n : Nat) (xs : List Nat) : Int := (xs.map fun x => tkKm n (dKD x)).sum

theorem numGT_eq_numKm (n : Nat) : numGT n = numKm n BgsLocal.KD := by
  rw [numGT_eq_KD]; unfold numKm; simp only [tkD_eq_tkKm]

/-! ### 5. Chunks of `KD` (one kernel certificate per chunk, `GTCert*_2899`) -/

/-- Chunk `c` of `KD` (`223` entries; `24 · 223 = 5352`). -/
def kdChunk (c : Nat) : List Nat := List.take 223 (List.drop (223 * c) BgsLocal.KD)

/-- The ten numerators `Num(1), …, Num(10)` of a sublist. -/
def numVec (xs : List Nat) : List Int := (List.range 10).map (fun i => numKm (i + 1) xs)

theorem numVec_getD (xs : List Nat) {n : Nat} (h1 : 1 ≤ n) (h10 : n ≤ 10) :
    (numVec xs).getD (n - 1) 0 = numKm n xs := by
  unfold numVec
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 1; omega

theorem sum_chunks (f : Nat → Int) (s : Nat) :
    ∀ (k : Nat) (l : List Nat), l.length ≤ s * k →
      (l.map f).sum = ∑ c ∈ Finset.range k, ((List.take s (List.drop (s * c) l)).map f).sum := by
  intro k
  induction k with
  | zero =>
    intro l hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp
  | succ k ih =>
    intro l hl
    have hl' : (List.drop s l).length ≤ s * k := by
      rw [List.length_drop]; rw [Nat.mul_succ] at hl; omega
    rw [Finset.sum_range_succ', Nat.mul_zero, List.drop_zero]
    conv_lhs => rw [← List.take_append_drop s l]
    rw [List.map_append, List.sum_append, ih (List.drop s l) hl', add_comm]
    refine congrArg (· + _) (Finset.sum_congr rfl fun c _ => ?_)
    have e : s + s * c = s * (c + 1) := by ring
    have e' : s * c + s = s * (c + 1) := by ring
    simp only [List.drop_drop, e, e']

theorem KD_length : BgsLocal.KD.length = 5352 := by
  have h := congrArg List.length BgsLocal.KD_rank
  rw [List.length_map, BgsLocal.keptList_length] at h
  exact h

theorem numKm_chunks (n : Nat) : numKm n BgsLocal.KD = ∑ c ∈ Finset.range 24, numKm n (kdChunk c) := by
  unfold numKm kdChunk
  exact sum_chunks (fun x => tkKm n (dKD x)) 223 24 BgsLocal.KD (by rw [KD_length])

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16

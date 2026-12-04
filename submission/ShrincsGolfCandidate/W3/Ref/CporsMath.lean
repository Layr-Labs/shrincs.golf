import ShrincsGolfCandidate.W3.Spec.Cpors
import ShrincsGolf.Riscv

/-!
# Wave 3 (`B2`) Pure CPORS Combinatorics, `bitLen17`, Sort Uniqueness & Octopus Equivalence (`CporsMath`)

Zero RISC-V execution state — pure arithmetic & list theorems shared by `SignPre` and `SignCpors`:
1. `bitLen17` (exact 21-insn branchless binary search for `Nat.log2 v + 1`, `1 ≤ v < 2^17`).
2. `octSizeAux_eq_adjBitLen`: exact closed-form Octopus size identity
   `octSizeAux a xs + 2 * xs.length = a + 2 + sumAdjBitLen xs`
   and `B2` specialization `octSize xs = 1 + sumAdjBitLen xs` (`a = 17, k = 9`).
3. `sort_eq_insertionSort`: any ascending permutation equals `List.insertionSort (· ≤ ·)`.
4. `subHas`, `subOctLvl`, and `flatMap_subOctLvl_eq_octHarvestAux`: exact equivalence between
   the recursive `hasTarget` per-level Octopus harvest in `procCporsTree` and `W3.Spec.octHarvestAux`.
-/

namespace ShrincsGolfCandidate.W3.Ref.CporsMath
open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.W3.Spec

/-! ### 1. Exact 21-insn branchless `bitLen17` = `Nat.log2 v + 1` -/

/-- Exact 64-bit word expression computed by `blkSignOctStep`'s 21-instruction branchless
binary search on `1 ≤ a0 < 2^17`. -/
def bitLen17 (a0 : Word) : Word :=
  let s1 := (a0 >>> 16) <<< 4
  let a1 := a0 >>> s1.toNat
  let b1 := s1 + 1#64
  let s2 := (if 0#64 < (a1 >>> 8) then 1#64 else 0#64) <<< 3
  let a2 := a1 >>> s2.toNat
  let b2 := b1 + s2
  let s3 := (if 0#64 < (a2 >>> 4) then 1#64 else 0#64) <<< 2
  let a3 := a2 >>> s3.toNat
  let b3 := b2 + s3
  let s4 := (if 0#64 < (a3 >>> 2) then 1#64 else 0#64) <<< 1
  let a4 := a3 >>> s4.toNat
  let b4 := b3 + s4
  b4 + (a4 >>> 1)

theorem nat_log2_div_two (n : Nat) (h : 2 ≤ n) : Nat.log2 n = 1 + Nat.log2 (n / 2) := by
  rw [Nat.log2_def, if_pos h]
  omega

theorem nat_log2_div_pow2 (k : Nat) : ∀ (n : Nat), 2 ^ k ≤ n →
    Nat.log2 n = k + Nat.log2 (n / 2 ^ k) := by
  induction k with
  | zero => intro n _; simp
  | succ k ih =>
    intro n hn
    have h2 : 2 ≤ n := by
      have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hk : 2 ^ k ≤ n / 2 := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      simpa [Nat.pow_succ] using hn
    rw [nat_log2_div_two n h2, ih (n / 2) hk, Nat.div_div_eq_div_mul,
      show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
    omega

private theorem bv_ushr_toNat (x : Word) (k : Nat) : (x >>> k).toNat = x.toNat / 2 ^ k := by
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bitLen_step_aux (w k : Nat) (hk : k = 8 ∨ k = 4 ∨ k = 2)
    (hw1 : 1 ≤ w) (hw2 : w < 2 ^ (2 * k)) :
    let sn := if 2 ^ k ≤ w then k else 0
    let w' := w / 2 ^ sn
    let sh : Word := (if 0#64 < ((BitVec.ofNat 64 w) >>> k) then 1#64 else 0#64) <<< (Nat.log2 k)
    sh = BitVec.ofNat 64 sn ∧
    ((BitVec.ofNat 64 w) >>> sh.toNat) = BitVec.ofNat 64 w' ∧
    1 ≤ w' ∧ w' < 2 ^ k ∧ Nat.log2 w = sn + Nat.log2 w' := by
  have hpow_lt : 2 ^ (2 * k) < 2 ^ 64 := by rcases hk with rfl | rfl | rfl <;> decide
  have hw_lt64 : w < 2 ^ 64 := lt_trans hw2 hpow_lt
  have hlt_iff : (0#64 < ((BitVec.ofNat 64 w) >>> k)) ↔ 2 ^ k ≤ w := by
    simp only [BitVec.lt_def, bv_ushr_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hw_lt64, Nat.zero_mod]
    rw [Nat.pos_iff_ne_zero, ne_eq, Nat.div_eq_zero_iff]
    have hp : 2 ^ k ≠ 0 := by positivity
    omega
  have hsh : ((if 0#64 < ((BitVec.ofNat 64 w) >>> k) then (1#64 : Word) else 0#64) <<< Nat.log2 k) =
      BitVec.ofNat 64 (if 2 ^ k ≤ w then k else 0) := by
    apply BitVec.eq_of_toNat_eq
    by_cases h : 2 ^ k ≤ w
    · rw [if_pos (hlt_iff.mpr h), if_pos h]
      rcases hk with rfl | rfl | rfl <;> decide
    · rw [if_neg (mt hlt_iff.mp h), if_neg h]
      rcases hk with rfl | rfl | rfl <;> decide
  refine ⟨hsh, ?_, ?_, ?_, ?_⟩
  · rw [hsh]; apply BitVec.eq_of_toNat_eq
    simp only [bv_ushr_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt64]
    have hsn : (if 2 ^ k ≤ w then k else 0) < 2 ^ 64 := by
      rcases hk with rfl | rfl | rfl <;> split_ifs <;> decide
    rw [Nat.mod_eq_of_lt hsn,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self w _) hw_lt64)]
  · split_ifs with h
    · exact Nat.div_pos h (by positivity)
    · simpa using hw1
  · split_ifs with h
    · rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [← Nat.pow_add, ← Nat.two_mul]; exact hw2
    · simpa using Nat.lt_of_not_ge h
  · split_ifs with h
    · exact nat_log2_div_pow2 k w h
    · simp

theorem bitLen17_toNat (v : Nat) (h1 : 1 ≤ v) (h2 : v < 2 ^ 17) :
    (bitLen17 (BitVec.ofNat 64 v)).toNat = Nat.log2 v + 1 := by
  have hv_lt64 : v < 2 ^ 64 := lt_trans h2 (by decide)
  have ha0 : (BitVec.ofNat 64 v).toNat = v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt64]
  let s1n : Nat := if 2 ^ 16 ≤ v then 16 else 0
  let v1 : Nat := v / 2 ^ s1n
  have hs1 : (((BitVec.ofNat 64 v) >>> 16) <<< 4 : Word) = BitVec.ofNat 64 s1n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, bv_ushr_toNat, ha0, BitVec.toNat_ofNat]
    dsimp only [s1n]
    split_ifs with h
    · have hdiv : v / 2 ^ 16 = 1 := by omega
      rw [hdiv]; decide
    · have hdiv : v / 2 ^ 16 = 0 := by omega
      rw [hdiv]; decide
  have hv1_bounds : 1 ≤ v1 ∧ v1 < 2 ^ 16 := by dsimp only [v1, s1n]; split_ifs <;> omega
  have hlog1 : Nat.log2 v = s1n + Nat.log2 v1 := by
    dsimp only [v1, s1n]; split_ifs with h
    · exact nat_log2_div_pow2 16 v h
    · simp
  have ha1 : ((BitVec.ofNat 64 v) >>> (((BitVec.ofNat 64 v) >>> 16) <<< 4 : Word).toNat) =
      BitVec.ofNat 64 v1 := by
    rw [hs1]; apply BitVec.eq_of_toNat_eq
    simp only [bv_ushr_toNat, ha0, BitVec.toNat_ofNat]
    have hs1_lt : s1n < 2 ^ 64 := by dsimp only [s1n]; split_ifs <;> decide
    have hv1_lt : v1 < 2 ^ 64 := lt_trans hv1_bounds.2 (by decide)
    rw [Nat.mod_eq_of_lt hs1_lt, Nat.mod_eq_of_lt hv1_lt]
  have st2 := bitLen_step_aux v1 8 (Or.inl rfl) hv1_bounds.1 hv1_bounds.2
  dsimp only at st2; rw [show Nat.log2 8 = 3 by decide] at st2
  rcases st2 with ⟨hs2, ha2, hv2_1, hv2_2, hlog2⟩
  set s2n := if 2 ^ 8 ≤ v1 then 8 else 0
  set v2 := v1 / 2 ^ s2n
  have st3 := bitLen_step_aux v2 4 (Or.inr (Or.inl rfl)) hv2_1 hv2_2
  dsimp only at st3; rw [show Nat.log2 4 = 2 by decide] at st3
  rcases st3 with ⟨hs3, ha3, hv3_1, hv3_2, hlog3⟩
  set s3n := if 2 ^ 4 ≤ v2 then 4 else 0
  set v3 := v2 / 2 ^ s3n
  have st4 := bitLen_step_aux v3 2 (Or.inr (Or.inr rfl)) hv3_1 hv3_2
  dsimp only at st4; rw [show Nat.log2 2 = 1 by decide] at st4
  rcases st4 with ⟨hs4, ha4, hv4_1, hv4_2, hlog4⟩
  set s4n := if 2 ^ 2 ≤ v3 then 2 else 0
  set v4 := v3 / 2 ^ s4n
  have hlog5 : Nat.log2 v4 = v4 / 2 := by
    have hv4_cases : v4 = 1 ∨ v4 = 2 ∨ v4 = 3 := by omega
    rcases hv4_cases with h | h | h <;> rw [h] <;> decide
  have hb1 : s1n ≤ 16 := by dsimp only [s1n]; split_ifs <;> omega
  have hb2 : s2n ≤ 8 := by dsimp only [s2n]; split_ifs <;> omega
  have hb3 : s3n ≤ 4 := by dsimp only [s3n]; split_ifs <;> omega
  have hb4 : s4n ≤ 2 := by dsimp only [s4n]; split_ifs <;> omega
  have heq : bitLen17 (BitVec.ofNat 64 v) =
      ((((BitVec.ofNat 64 s1n + 1#64) + BitVec.ofNat 64 s2n) + BitVec.ofNat 64 s3n) +
        BitVec.ofNat 64 s4n) + ((BitVec.ofNat 64 v4) >>> 1) := by
    unfold bitLen17
    dsimp only
    rw [ha1, ha2, ha3, ha4, hs1, hs2, hs3, hs4]
  rw [heq]
  simp only [BitVec.toNat_add, bv_ushr_toNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : s1n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s2n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s3n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s4n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : v4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s1n + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s1n + 1 + s2n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s1n + 1 + s2n + s3n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s1n + 1 + s2n + s3n + s4n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : s1n + 1 + s2n + s3n + s4n + v4 / 2 ^ 1 < 2 ^ 64)]
  omega

/-! ### 2. Exact closed-form Octopus size identity (`octSizeAux_eq_adjBitLen`) -/

def sumAdjBitLen : List Nat → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (Nat.log2 (x ^^^ y) + 1) + sumAdjBitLen (y :: rest)

private theorem nat_xor_div_two (x y : Nat) : (x / 2) ^^^ (y / 2) = (x ^^^ y) / 2 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_div_two]

private theorem nat_xor_ne_zero_of_lt {x y : Nat} (h : x < y) : x ^^^ y ≠ 0 := by
  intro heq
  have hxy : x = y := by
    apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun n => n.testBit i) heq
    simp only [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
  omega

private theorem bitLen_xor_same_half {x y : Nat} (hlt : x < y) (hh : x / 2 = y / 2) :
    Nat.log2 (x ^^^ y) + 1 = 1 := by
  have hx0 : x % 2 = 0 := by omega
  have hy : y = x + 1 := by omega
  have hxor : x ^^^ y = 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [hy, Nat.testBit_xor]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      have : (x + 1) % 2 = 1 := by omega
      simp [hx0, this]
    | succ k =>
      have h1 : (1 : Nat).testBit (k + 1) = false :=
        Nat.testBit_lt_two_pow (by have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega)
      rw [h1]
      simp only [Nat.testBit_succ, show (x + 1) / 2 = x / 2 by omega, Bool.xor_self]
  rw [hxor]; decide

private theorem bitLen_xor_diff_half {x y : Nat} (hlt : x < y) (hh : x / 2 ≠ y / 2) :
    Nat.log2 (x ^^^ y) + 1 = (Nat.log2 ((x / 2) ^^^ (y / 2)) + 1) + 1 := by
  have hlt' : x / 2 < y / 2 := by omega
  have hne : (x / 2) ^^^ (y / 2) ≠ 0 := nat_xor_ne_zero_of_lt hlt'
  rw [nat_xor_div_two] at hne
  have hge2 : 2 ≤ x ^^^ y := by omega
  rw [nat_log2_div_two (x ^^^ y) hge2, nat_xor_div_two]
  omega

private theorem ascStrict_nil : ascStrict [] = true := by rw [ascStrict]
private theorem ascStrict_singleton (x : Nat) : ascStrict [x] = true := by rw [ascStrict]

private theorem ascStrict_tail {x : Nat} {xs : List Nat} (h : ascStrict (x :: xs) = true) :
    ascStrict xs = true := by
  cases xs with
  | nil => exact ascStrict_nil
  | cons y rest =>
    rw [ascStrict] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2

private theorem ascStrict_head_lt {x y : Nat} {xs : List Nat}
    (h : ascStrict (x :: y :: xs) = true) : x < y := by
  rw [ascStrict] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem octStep_head : ∀ (x : Nat) (xs : List Nat),
    ∃ rest', (octStep (x :: xs)).1 = (x / 2) :: rest'
  | x, [] => ⟨[], by rw [octStep]⟩
  | x, y :: rest => by
    rw [octStep]
    split_ifs <;> exact ⟨_, rfl⟩

private theorem octStep_invariants : ∀ (xs : List Nat),
    ascStrict xs = true → xs ≠ [] →
    ascStrict (octStep xs).1 = true ∧
    (octStep xs).1 ≠ [] ∧
    (∀ u ∈ (octStep xs).1, ∃ x ∈ xs, u = x / 2) ∧
    2 * (octStep xs).1.length = (octStep xs).2 + xs.length ∧
    sumAdjBitLen (octStep xs).1 + (xs.length - 1) = sumAdjBitLen xs
  | [], _, hne => absurd rfl hne
  | [x], _, _ => by
    rw [octStep]
    refine ⟨ascStrict_singleton _, List.cons_ne_nil _ _, ?_, by simp, by simp [sumAdjBitLen]⟩
    intro u hu; simp only [List.mem_singleton] at hu; exact ⟨x, List.mem_singleton_self _, hu⟩
  | x :: y :: rest, hasc, _ => by
    have hxy : x < y := ascStrict_head_lt hasc
    have hasc_yr : ascStrict (y :: rest) = true := ascStrict_tail hasc
    rw [octStep]
    split_ifs with hh
    · -- x / 2 = y / 2
      have hbl_xy : Nat.log2 (x ^^^ y) + 1 = 1 := bitLen_xor_same_half hxy hh
      cases rest with
      | nil =>
        rw [octStep]
        refine ⟨ascStrict_singleton _, List.cons_ne_nil _ _, ?_, by simp, ?_⟩
        · intro u hu; simp only [List.mem_singleton] at hu
          exact ⟨x, List.mem_cons_self, hu⟩
        · simp [sumAdjBitLen, hbl_xy]
      | cons z rest' =>
        have hyz : y < z := ascStrict_head_lt hasc_yr
        have hasc_zr : ascStrict (z :: rest') = true := ascStrict_tail hasc_yr
        have ih := octStep_invariants (z :: rest') hasc_zr (List.cons_ne_nil _ _)
        rcases ih with ⟨ih_asc, ih_ne, ih_mem, ih_len, ih_sum⟩
        obtain ⟨r', hr'⟩ := octStep_head z rest'
        have hy_odd : y % 2 = 1 := by omega
        have hlt_half : x / 2 < z / 2 := by omega
        have hbl_yz : Nat.log2 (y ^^^ z) + 1 = (Nat.log2 ((x / 2) ^^^ (z / 2)) + 1) + 1 := by
          rw [hh]; exact bitLen_xor_diff_half hyz (by omega)
        refine ⟨?_, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
        · rw [hr'] at ih_asc ⊢
          rw [ascStrict]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hlt_half, ih_asc⟩
        · intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu'
          · exact ⟨x, List.mem_cons_self, rfl⟩
          · obtain ⟨w, hw, rfl⟩ := ih_mem u hu'
            exact ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw), rfl⟩
        · simp only [List.length_cons] at ih_len ⊢; omega
        · rw [hr'] at ih_sum ⊢
          simp only [sumAdjBitLen, List.length_cons] at ih_sum ⊢
          omega
    · -- x / 2 ≠ y / 2
      have ih := octStep_invariants (y :: rest) hasc_yr (List.cons_ne_nil _ _)
      rcases ih with ⟨ih_asc, ih_ne, ih_mem, ih_len, ih_sum⟩
      obtain ⟨r', hr'⟩ := octStep_head y rest
      have hlt_half : x / 2 < y / 2 := by omega
      have hbl_xy : Nat.log2 (x ^^^ y) + 1 = (Nat.log2 ((x / 2) ^^^ (y / 2)) + 1) + 1 :=
        bitLen_xor_diff_half hxy hh
      refine ⟨?_, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
      · rw [hr'] at ih_asc ⊢
        rw [ascStrict]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlt_half, ih_asc⟩
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact ⟨x, List.mem_cons_self, rfl⟩
        · obtain ⟨w, hw, rfl⟩ := ih_mem u hu'
          exact ⟨w, List.mem_cons_of_mem _ hw, rfl⟩
      · simp only [List.length_cons] at ih_len ⊢; omega
      · rw [hr'] at ih_sum ⊢
        simp only [sumAdjBitLen, List.length_cons] at ih_sum ⊢
        omega
termination_by xs => xs.length

theorem octSizeAux_eq_adjBitLen : ∀ (a : Nat) (xs : List Nat),
    ascStrict xs = true → xs ≠ [] → (∀ x ∈ xs, x < 2 ^ a) →
    octSizeAux a xs + 2 * xs.length = a + 2 + sumAdjBitLen xs
  | 0, xs, hasc, hne, hlt => by
    cases xs with
    | nil => exact absurd rfl hne
    | cons x rest =>
      have hx0 : x = 0 := by have := hlt x List.mem_cons_self; omega
      cases rest with
      | nil => simp [octSizeAux, sumAdjBitLen]
      | cons y rest' =>
        have hxy := ascStrict_head_lt hasc
        have hy0 := hlt y (List.mem_cons_of_mem _ List.mem_cons_self)
        omega
  | a + 1, xs, hasc, hne, hlt => by
    have hinv := octStep_invariants xs hasc hne
    rcases hinv with ⟨h_asc, h_ne, h_mem, h_len, h_sum⟩
    have hlt' : ∀ u ∈ (octStep xs).1, u < 2 ^ a := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := h_mem u hu
      have hxlt := hlt x hx
      rw [Nat.pow_succ] at hxlt
      omega
    have ih := octSizeAux_eq_adjBitLen a (octStep xs).1 h_asc h_ne hlt'
    have hpos : 1 ≤ xs.length := by cases xs with | nil => exact absurd rfl hne | cons _ _ => simp
    simp only [octSizeAux]
    omega

theorem octSize_eq_one_add_sumAdj (xs : List Nat)
    (hasc : ascStrict xs = true) (hlen : xs.length = 9) (hlt : ∀ x ∈ xs, x < 2 ^ 17) :
    octSize xs = 1 + sumAdjBitLen xs := by
  have hne : xs ≠ [] := by intro h; subst h; simp at hlen
  have h := octSizeAux_eq_adjBitLen 17 xs hasc hne hlt
  unfold octSize CP_A
  omega

/-! ### 3. Insertion sort uniqueness on `List Nat` -/

theorem pairwise_le_perm_eq {l1 l2 : List Nat}
    (hp : l1.Perm l2) (h1 : l1.Pairwise (· ≤ ·)) (h2 : l2.Pairwise (· ≤ ·)) : l1 = l2 :=
  hp.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba) h1 h2

theorem sort_eq_insertionSort {l l' : List Nat}
    (hp : l'.Perm l) (hsorted : l'.Pairwise (· ≤ ·)) :
    l' = l.insertionSort (· ≤ ·) :=
  pairwise_le_perm_eq (hp.trans (List.perm_insertionSort (· ≤ ·) l).symm)
    hsorted (List.pairwise_insertionSort (· ≤ ·) l)

/-! ### 4. Recursive `hasTarget` Octopus harvest ↔ `W3.Spec.octHarvestAux` -/

/-- Whether subtree `(t, sp)` (covering leaves `[2*sp, 2*(sp + 2^t))`) contains a target index. -/
def subHas (t sp : Nat) (idxs : List Nat) : Bool :=
  idxs.any (fun x => decide (2 * sp ≤ x ∧ x < 2 * (sp + 2 ^ t)))

/-- Per-level Octopus auth nodes harvested during recursive depth-first `procCporsTree (t, sp)`. -/
def subOctLvl (tab : CpTab) (idxs : List Nat) : (t : Nat) → (sp : Nat) → Nat → List (Bytes 16)
  | 0, sp, l =>
    if l = 0 then
      let h0 := idxs.any (fun x => decide (x = 2 * sp))
      let h1 := idxs.any (fun x => decide (x = 2 * sp + 1))
      if !h0 && h1 then [tab.node 0 (2 * sp)]
      else if h0 && !h1 then [tab.node 0 (2 * sp + 1)]
      else []
    else []
  | t + 1, sp, l =>
    if l < t + 1 then
      subOctLvl tab idxs t sp l ++ subOctLvl tab idxs t (sp + 2 ^ t) l
    else if l = t + 1 then
      let hl := subHas t sp idxs
      let hr := subHas t (sp + 2 ^ t) idxs
      if !hl && hr then [tab.node (t + 1) (sp / 2 ^ t)]
      else if hl && !hr then [tab.node (t + 1) (sp / 2 ^ t + 1)]
      else []
    else []

/-- Active sorted node indices at height `l` (`l` applications of `(octStep ·).1`). -/
def activeAt : Nat → List Nat → List Nat
  | 0, xs => xs
  | l + 1, xs => activeAt l (octStep xs).1

/-- Linear scan of sibling pairs `(2*p, 2*p+1)` at height `l` for `p ∈ [lo, lo + count)`. -/
def levelAuthScan (tab : CpTab) (idxs : List Nat) (l : Nat) : Nat → Nat → List (Bytes 16)
  | _, 0 => []
  | lo, n + 1 =>
    let h0 := idxs.any (fun x => decide (x / 2 ^ l = 2 * lo))
    let h1 := idxs.any (fun x => decide (x / 2 ^ l = 2 * lo + 1))
    let cur :=
      if !h0 && h1 then [tab.node l (2 * lo)]
      else if h0 && !h1 then [tab.node l (2 * lo + 1)]
      else []
    cur ++ levelAuthScan tab idxs l (lo + 1) n

private theorem levelAuthScan_add (tab : CpTab) (idxs : List Nat) (l : Nat) :
    ∀ (lo a b : Nat),
      levelAuthScan tab idxs l lo (a + b) =
        levelAuthScan tab idxs l lo a ++ levelAuthScan tab idxs l (lo + a) b
  | lo, 0, b => by simp [levelAuthScan]
  | lo, a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [levelAuthScan, List.append_assoc]
    rw [levelAuthScan_add tab idxs l (lo + 1) a b, show lo + 1 + a = lo + (a + 1) by omega]

private theorem subHas_iff_div (t sp : Nat) (hsp : sp % 2 ^ t = 0) (idxs : List Nat) :
    subHas t sp idxs = idxs.any (fun x => decide (x / 2 ^ (t + 1) = sp / 2 ^ t)) := by
  unfold subHas
  congr 1; funext x
  rw [decide_eq_decide]
  have hmul : (sp / 2 ^ t) * 2 ^ t = sp := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hsp)
  have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ (t + 1) := by positivity
  have hdm := Nat.div_add_mod x (2 ^ (t + 1))
  have hml := Nat.mod_lt x hpos
  have h2sp : 2 ^ (t + 1) * (sp / 2 ^ t) = 2 * sp := by rw [hpow]; linarith [hmul]
  constructor
  · intro ⟨hlo, hhi⟩
    have hlo' : (sp / 2 ^ t) * 2 ^ (t + 1) ≤ x := by linarith
    have hhi' : x < (sp / 2 ^ t + 1) * 2 ^ (t + 1) := by rw [Nat.add_mul, Nat.one_mul, hpow]; linarith
    have h1 : sp / 2 ^ t ≤ x / 2 ^ (t + 1) := (Nat.le_div_iff_mul_le hpos).mpr hlo'
    have h2 : x / 2 ^ (t + 1) < sp / 2 ^ t + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hhi'
    omega
  · intro heq
    rw [heq, h2sp] at hdm
    constructor
    · omega
    · rw [hpow] at hml; omega

theorem subOctLvl_eq_levelAuthScan (tab : CpTab) (idxs : List Nat) :
    ∀ (t sp l : Nat), l ≤ t → sp % 2 ^ t = 0 →
      subOctLvl tab idxs t sp l = levelAuthScan tab idxs l (sp / 2 ^ l) (2 ^ (t - l))
  | 0, sp, l, hlt, _ => by
    have hl0 : l = 0 := by omega
    subst hl0
    simp [subOctLvl, levelAuthScan]
  | t + 1, sp, l, hlt, hsp => by
    by_cases hlt' : l < t + 1
    · have hsp_t : sp % 2 ^ t = 0 := by
        have hd : 2 ^ t ∣ 2 ^ (t + 1) := ⟨2, by rw [Nat.pow_succ]⟩
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero hsp))
      have hsp2_t : (sp + 2 ^ t) % 2 ^ t = 0 := by
        rw [Nat.add_mod, hsp_t, Nat.mod_self]; simp
      have hdiv_add : (sp + 2 ^ t) / 2 ^ l = sp / 2 ^ l + 2 ^ (t - l) := by
        have hdl : 2 ^ l ∣ 2 ^ t := ⟨2 ^ (t - l), by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]⟩
        have hpow : 2 ^ t / 2 ^ l = 2 ^ (t - l) := by
          rw [Nat.pow_div (by omega) (by omega)]
        rw [Nat.add_div_of_dvd_left hdl, hpow]
      have hexp : 2 ^ (t + 1 - l) = 2 ^ (t - l) + 2 ^ (t - l) := by
        rw [show t + 1 - l = (t - l) + 1 by omega, Nat.pow_succ]; omega
      simp only [subOctLvl, hlt', ite_true]
      rw [subOctLvl_eq_levelAuthScan tab idxs t sp l (by omega) hsp_t,
          subOctLvl_eq_levelAuthScan tab idxs t (sp + 2 ^ t) l (by omega) hsp2_t,
          hexp, levelAuthScan_add, hdiv_add]
    · have hl_eq : l = t + 1 := by omega
      subst hl_eq
      have hsp_t : sp % 2 ^ t = 0 := by
        have hd : 2 ^ t ∣ 2 ^ (t + 1) := ⟨2, by rw [Nat.pow_succ]⟩
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero hsp))
      have hsp2_t : (sp + 2 ^ t) % 2 ^ t = 0 := by
        rw [Nat.add_mod, hsp_t, Nat.mod_self]; simp
      have h2lo : sp / 2 ^ t = 2 * (sp / 2 ^ (t + 1)) := by
        have hm1 : (sp / 2 ^ t) * 2 ^ t = sp := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hsp_t)
        have hm2 : (sp / 2 ^ (t + 1)) * 2 ^ (t + 1) = sp :=
          Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hsp)
        have hp : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
        have hpos : 0 < 2 ^ t := by positivity
        have hmul : (sp / 2 ^ t) * 2 ^ t = (2 * (sp / 2 ^ (t + 1))) * 2 ^ t :=
          calc (sp / 2 ^ t) * 2 ^ t = sp := hm1
            _ = (sp / 2 ^ (t + 1)) * 2 ^ (t + 1) := hm2.symm
            _ = (2 * (sp / 2 ^ (t + 1))) * 2 ^ t := by rw [hp]; ring
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      have h2lo1 : (sp + 2 ^ t) / 2 ^ t = 2 * (sp / 2 ^ (t + 1)) + 1 := by
        rw [Nat.add_div_right _ (by positivity), h2lo]
      simp only [subOctLvl, lt_irrefl, ite_false, ite_true, Nat.sub_self, Nat.pow_zero,
        levelAuthScan, List.append_nil]
      rw [subHas_iff_div t sp hsp_t, subHas_iff_div t (sp + 2 ^ t) hsp2_t, h2lo, h2lo1]

private theorem mem_octStep_fst_iff : ∀ (xs : List Nat),
    ascStrict xs = true → ∀ (u : Nat), u ∈ (octStep xs).1 ↔ ∃ x ∈ xs, x / 2 = u
  | [], _, u => by simp [octStep]
  | [x], _, u => by simp [octStep, eq_comm]
  | x :: y :: rest', hasc, u => by
    have hasc_yr := ascStrict_tail hasc
    rw [octStep]
    split_ifs with hh
    · have hasc_r := ascStrict_tail hasc_yr
      have ih_r := mem_octStep_fst_iff rest' hasc_r u
      simp only [List.mem_cons]
      constructor
      · rintro (rfl | hu)
        · exact ⟨x, Or.inl rfl, rfl⟩
        · obtain ⟨w, hw, rfl⟩ := ih_r.mp hu
          exact ⟨w, Or.inr (Or.inr hw), rfl⟩
      · rintro ⟨w, (rfl | rfl | hw), rfl⟩
        · exact Or.inl rfl
        · exact Or.inl hh.symm
        · exact Or.inr (ih_r.mpr ⟨w, hw, rfl⟩)
    · have ih_yr := mem_octStep_fst_iff (y :: rest') hasc_yr u
      constructor
      · intro hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨x, List.mem_cons_self, rfl⟩
        · obtain ⟨w, hw, rfl⟩ := ih_yr.mp hu'
          exact ⟨w, List.mem_cons_of_mem _ hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih_yr.mpr ⟨w, hw', rfl⟩)
termination_by xs => xs.length

theorem activeAt_invariants (l : Nat) : ∀ (xs : List Nat),
    ascStrict xs = true → xs ≠ [] →
    ascStrict (activeAt l xs) = true ∧
    activeAt l xs ≠ [] ∧
    (activeAt l xs).length ≤ xs.length ∧
    (∀ u, u ∈ activeAt l xs ↔ ∃ x ∈ xs, x / 2 ^ l = u) := by
  induction l with
  | zero =>
    intro xs hasc hne
    refine ⟨hasc, hne, le_refl _, fun u => by simp [activeAt]⟩
  | succ l ih =>
    intro xs hasc hne
    have hinv := octStep_invariants xs hasc hne
    have hlen : (octStep xs).1.length ≤ xs.length := octStep_length_le xs
    have hih := ih (octStep xs).1 hinv.1 hinv.2.1
    refine ⟨hih.1, hih.2.1, hih.2.2.1.trans hlen, fun u => ?_⟩
    simp only [activeAt, hih.2.2.2, mem_octStep_fst_iff xs hasc]
    constructor
    · rintro ⟨v, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ l = 2 ^ (l + 1) by rw [Nat.pow_succ, Nat.mul_comm]]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x / 2, ⟨x, hx, rfl⟩, by rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ l = 2 ^ (l + 1) by rw [Nat.pow_succ, Nat.mul_comm]]⟩

private theorem octHarvestStep_fst_eq_octStep (tab : CpTab) (l : Nat) :
    ∀ (xs : List Nat), (octHarvestStep tab l xs).1 = (octStep xs).1
  | [] => by rw [octHarvestStep, octStep]
  | [x] => by rw [octHarvestStep, octStep]
  | x :: y :: rest => by
    rw [octHarvestStep, octStep]
    split_ifs
    · simp [octHarvestStep_fst_eq_octStep tab l rest]
    · simp [octHarvestStep_fst_eq_octStep tab l (y :: rest)]
termination_by xs => xs.length

private theorem octHarvestStep_snd_length (tab : CpTab) (l : Nat) :
    ∀ (xs : List Nat), (octHarvestStep tab l xs).2.length = (octStep xs).2
  | [] => by rw [octHarvestStep, octStep]; rfl
  | [x] => by rw [octHarvestStep, octStep]; rfl
  | x :: y :: rest => by
    rw [octHarvestStep, octStep]
    split_ifs
    · exact octHarvestStep_snd_length tab l rest
    · simp [octHarvestStep_snd_length tab l (y :: rest)]
termination_by xs => xs.length

private theorem ascStrict_mem_gt {x : Nat} {xs : List Nat} (hasc : ascStrict (x :: xs) = true) :
    ∀ y ∈ xs, x < y := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons z rest ih =>
    have hxz := ascStrict_head_lt hasc
    have hzr := ascStrict_tail hasc
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hxz
    · exact lt_trans hxz (ih hzr y hy')

private theorem levelAuthScan_eq_octHarvestStep_aux (tab : CpTab) (idxs : List Nat) (l : Nat) :
    ∀ (count lo : Nat) (xs : List Nat),
      ascStrict xs = true →
      (∀ u, u ∈ xs ↔ 2 * lo ≤ u ∧ u < 2 * (lo + count) ∧ idxs.any (fun x => decide (x / 2 ^ l = u)) = true) →
      levelAuthScan tab idxs l lo count = (octHarvestStep tab l xs).2
  | 0, lo, xs, _, hmem => by
    have hnil : xs = [] := by
      cases xs with
      | nil => rfl
      | cons u _ => have := (hmem u).mp List.mem_cons_self; omega
    subst hnil; rw [levelAuthScan, octHarvestStep]
  | n + 1, lo, xs, hasc, hmem => by
    simp only [levelAuthScan]
    have h0_iff : idxs.any (fun x => decide (x / 2 ^ l = 2 * lo)) = true ↔ 2 * lo ∈ xs := by
      rw [hmem]; exact ⟨fun h => ⟨le_refl _, by omega, h⟩, fun h => h.2.2⟩
    have h1_iff : idxs.any (fun x => decide (x / 2 ^ l = 2 * lo + 1)) = true ↔ 2 * lo + 1 ∈ xs := by
      rw [hmem]; exact ⟨fun h => ⟨by omega, by omega, h⟩, fun h => h.2.2⟩
    have hall_ge : ∀ u ∈ xs, 2 * lo ≤ u := fun u hu => ((hmem u).mp hu).1
    cases h0 : idxs.any (fun x => decide (x / 2 ^ l = 2 * lo)) with
    | false =>
      cases h1 : idxs.any (fun x => decide (x / 2 ^ l = 2 * lo + 1)) with
      | false =>
        have hnot0 : 2 * lo ∉ xs := by intro hm; rw [← h0_iff] at hm; simp [h0] at hm
        have hnot1 : 2 * lo + 1 ∉ xs := by intro hm; rw [← h1_iff] at hm; simp [h1] at hm
        simp only [Bool.not_false, Bool.and_false, Bool.false_eq_true, ite_false]
        apply levelAuthScan_eq_octHarvestStep_aux tab idxs l n (lo + 1) xs hasc
        intro u
        constructor
        · intro hu
          have hne0 : u ≠ 2 * lo := fun heq => hnot0 (heq ▸ hu)
          have hne1 : u ≠ 2 * lo + 1 := fun heq => hnot1 (heq ▸ hu)
          have hm := (hmem u).mp hu
          exact ⟨by omega, by omega, hm.2.2⟩
        · intro ⟨hlo, hhi, ha⟩; exact (hmem u).mpr ⟨by omega, by omega, ha⟩
      | true =>
        have hin1 : 2 * lo + 1 ∈ xs := h1_iff.mp h1
        have hnot0 : 2 * lo ∉ xs := by intro hm; rw [← h0_iff] at hm; simp [h0] at hm
        cases xs with
        | nil => cases hin1
        | cons x rest =>
          have hx_eq : x = 2 * lo + 1 := by
            have hge := hall_ge x List.mem_cons_self
            have hne0 : x ≠ 2 * lo := fun heq => hnot0 (heq ▸ List.mem_cons_self)
            rcases List.mem_cons.mp hin1 with rfl | hrest
            · rfl
            · have := ascStrict_mem_gt hasc (2 * lo + 1) hrest; omega
          subst hx_eq
          have hrest_gt : ∀ u ∈ rest, 2 * (lo + 1) ≤ u := by
            intro u hu; have := ascStrict_mem_gt hasc u hu; omega
          have hih := levelAuthScan_eq_octHarvestStep_aux tab idxs l n (lo + 1) rest (ascStrict_tail hasc) (by
            intro u; constructor
            · intro hu
              have hm := (hmem u).mp (List.mem_cons_of_mem _ hu)
              exact ⟨hrest_gt u hu, by omega, hm.2.2⟩
            · intro ⟨hlo, hhi, ha⟩
              have hm := (hmem u).mpr ⟨by omega, by omega, ha⟩
              rcases List.mem_cons.mp hm with heq | hu'
              · omega
              · exact hu')
          simp only [Bool.not_false, Bool.and_true, ite_true, List.singleton_append]
          rw [hih]
          cases rest with
          | nil =>
            rw [octHarvestStep, octHarvestStep]
            simp [sibIdx, show (2 * lo + 1) % 2 = 1 by omega]
          | cons y rest' =>
            have hy_ge := hrest_gt y List.mem_cons_self
            have hne_div : (2 * lo + 1) / 2 ≠ y / 2 := by omega
            rw [octHarvestStep, if_neg hne_div]
            simp [sibIdx, show (2 * lo + 1) % 2 = 1 by omega]
    | true =>
      have hin0 : 2 * lo ∈ xs := h0_iff.mp h0
      cases xs with
      | nil => cases hin0
      | cons x rest =>
        have hx_eq : x = 2 * lo := by
          have hge := hall_ge x List.mem_cons_self
          rcases List.mem_cons.mp hin0 with rfl | hrest
          · rfl
          · have := ascStrict_mem_gt hasc (2 * lo) hrest; omega
        subst hx_eq
        cases h1 : idxs.any (fun x => decide (x / 2 ^ l = 2 * lo + 1)) with
        | false =>
          have hnot1 : 2 * lo + 1 ∉ (2 * lo) :: rest := by
            intro hm; rw [← h1_iff] at hm; simp [h1] at hm
          have hrest_gt : ∀ u ∈ rest, 2 * (lo + 1) ≤ u := by
            intro u hu
            have hgt := ascStrict_mem_gt hasc u hu
            have hne1 : u ≠ 2 * lo + 1 := fun heq => hnot1 (List.mem_cons_of_mem _ (heq ▸ hu))
            omega
          have hih := levelAuthScan_eq_octHarvestStep_aux tab idxs l n (lo + 1) rest (ascStrict_tail hasc) (by
            intro u; constructor
            · intro hu
              have hm := (hmem u).mp (List.mem_cons_of_mem _ hu)
              exact ⟨hrest_gt u hu, by omega, hm.2.2⟩
            · intro ⟨hlo, hhi, ha⟩
              have hm := (hmem u).mpr ⟨by omega, by omega, ha⟩
              rcases List.mem_cons.mp hm with heq | hu'
              · omega
              · exact hu')
          simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_true, Bool.false_eq_true,
            ite_true, ite_false, List.singleton_append]
          rw [hih]
          cases rest with
          | nil =>
            rw [octHarvestStep, octHarvestStep]
            simp [sibIdx, show (2 * lo) % 2 = 0 by omega]
          | cons y rest' =>
            have hy_ge := hrest_gt y List.mem_cons_self
            have hne_div : (2 * lo) / 2 ≠ y / 2 := by omega
            rw [octHarvestStep, if_neg hne_div]
            simp [sibIdx, show (2 * lo) % 2 = 0 by omega]
        | true =>
          have hin1 : 2 * lo + 1 ∈ (2 * lo) :: rest := h1_iff.mp h1
          cases rest with
          | nil => simp at hin1
          | cons y rest' =>
            have hy_eq : y = 2 * lo + 1 := by
              have hgt := ascStrict_mem_gt hasc y List.mem_cons_self
              rcases List.mem_cons.mp hin1 with h01 | hrest1
              · omega
              · rcases List.mem_cons.mp hrest1 with rfl | hrest'
                · rfl
                · have := ascStrict_mem_gt (ascStrict_tail hasc) (2 * lo + 1) hrest'; omega
            subst hy_eq
            have hrest'_gt : ∀ u ∈ rest', 2 * (lo + 1) ≤ u := by
              intro u hu; have := ascStrict_mem_gt (ascStrict_tail hasc) u hu; omega
            have hih := levelAuthScan_eq_octHarvestStep_aux tab idxs l n (lo + 1) rest'
              (ascStrict_tail (ascStrict_tail hasc)) (by
                intro u; constructor
                · intro hu
                  have hm := (hmem u).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
                  exact ⟨hrest'_gt u hu, by omega, hm.2.2⟩
                · intro ⟨hlo, hhi, ha⟩
                  have hm := (hmem u).mpr ⟨by omega, by omega, ha⟩
                  rcases List.mem_cons.mp hm with heq | hm'
                  · omega
                  · rcases List.mem_cons.mp hm' with heq | hu'
                    · omega
                    · exact hu')
            have hdiv_eq : 2 * lo / 2 = (2 * lo + 1) / 2 := by omega
            simp only [Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false, List.nil_append]
            rw [octHarvestStep, if_pos hdiv_eq]
            exact hih

theorem subOctLvl_eq_octHarvestStep (tab : CpTab) (idxs : List Nat) (l : Nat)
    (hasc : ascStrict idxs = true) (hne : idxs ≠ []) (hlt : ∀ x ∈ idxs, x < 2 ^ 17)
    (hl : l < 17) :
    subOctLvl tab idxs 16 0 l = (octHarvestStep tab l (activeAt l idxs)).2 := by
  rw [subOctLvl_eq_levelAuthScan tab idxs 16 0 l (by omega) (by simp)]
  rw [Nat.zero_div]
  have hact := activeAt_invariants l idxs hasc hne
  apply levelAuthScan_eq_octHarvestStep_aux tab idxs l (2 ^ (16 - l)) 0 (activeAt l idxs) hact.1
  intro u
  rw [hact.2.2.2 u]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_le, true_and, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxlt := hlt x hx
    have hpow : 2 * 2 ^ (16 - l) * 2 ^ l = 2 ^ 17 := by
      rw [Nat.mul_assoc, ← Nat.pow_add, show 16 - l + l = 16 by omega,
        show 2 * 2 ^ 16 = 2 ^ 17 by decide]
    have hlt_u : x / 2 ^ l < 2 * 2 ^ (16 - l) :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [hpow]; exact hxlt)
    exact ⟨hlt_u, x, hx, rfl⟩
  · rintro ⟨_, x, hx, heq⟩; exact ⟨x, hx, heq⟩

private theorem octHarvestAux_eq_flatMap (tab : CpTab) :
    ∀ (rem l : Nat) (xs : List Nat),
      octHarvestAux tab rem l xs =
        (List.range rem).flatMap (fun i => (octHarvestStep tab (l + i) (activeAt i xs)).2)
  | 0, _, _ => by simp [octHarvestAux]
  | rem + 1, l, xs => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [octHarvestAux, activeAt, Nat.add_zero, octHarvestStep_fst_eq_octStep]
    congr 1
    rw [octHarvestAux_eq_flatMap tab rem (l + 1) (octStep xs).1]
    congr 1; funext i
    simp only [show l + (i + 1) = l + 1 + i by omega]

theorem flatMap_subOctLvl_eq_octHarvestAux (tab : CpTab) (idxs : List Nat)
    (hasc : ascStrict idxs = true) (hne : idxs ≠ []) (hlt : ∀ x ∈ idxs, x < 2 ^ 17) :
    (List.range 17).flatMap (subOctLvl tab idxs 16 0) = octHarvestAux tab 17 0 idxs := by
  rw [octHarvestAux_eq_flatMap tab 17 0 idxs]
  apply List.flatMap_congr
  intro l hl
  have hl' : l < 17 := List.mem_range.mp hl
  simp only [Nat.zero_add]
  exact subOctLvl_eq_octHarvestStep tab idxs l hasc hne hlt hl'

theorem octHarvestAux_length (tab : CpTab) :
    ∀ (rem l : Nat) (xs : List Nat),
      (octHarvestAux tab rem l xs).length = octSizeAux rem xs
  | 0, _, _ => by simp [octHarvestAux, octSizeAux]
  | rem + 1, l, xs => by
    simp only [octHarvestAux, octSizeAux, List.length_append, octHarvestStep_snd_length,
      octHarvestStep_fst_eq_octStep]
    rw [octHarvestAux_length tab rem (l + 1) (octStep xs).1]

theorem subOctLvl_length_le_len (tab : CpTab) (idxs : List Nat) (l : Nat)
    (hasc : ascStrict idxs = true) (hne : idxs ≠ []) (hlt : ∀ x ∈ idxs, x < 2 ^ 17)
    (hl : l < 17) :
    (subOctLvl tab idxs 16 0 l).length ≤ idxs.length := by
  rw [subOctLvl_eq_octHarvestStep tab idxs l hasc hne hlt hl, octHarvestStep_snd_length]
  have hact := activeAt_invariants l idxs hasc hne
  have hinv := octStep_invariants (activeAt l idxs) hact.1 hact.2.1
  have h1 : (octStep (activeAt l idxs)).2 ≤ (activeAt l idxs).length := by
    have := octStep_length_le (activeAt l idxs); omega
  exact h1.trans hact.2.2.1

end ShrincsGolfCandidate.W3.Ref.CporsMath

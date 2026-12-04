import ShrincsGolfCandidate.W2.Spec.Thash

/-!
# Wave 3 `H_msg` Grinding and PORS+FP (`A = 17, k = 9, m_max = 94`)

Replaces Wave 2's 8-tree FORS(8, 14) with single-tree PORS+FP (`2^17 = 131,072` leaves, `k = 9`
distinct sorted leaves, Octopus authentication path capped at `PORS_MAX_AUTH = 94` sibling nodes,
plus 8-bit PoW `powVal < 78`).

* 64-bit word-aligned `H_msg` digest unpacking (`w0`: 44-bit `pos` + 8-bit `powVal` at byte 7;
  `w1`, `w2`, `w3`: 3 × 17-bit leaf indices each = 9 indices, zero cross-word splits).
* Canonical insertion sort (`sortList`), strict-sorted distinctness (`strictSorted`),
  level-by-level Octopus step (`octStep`, `octAuthCoords`, `octAuthCount`), top-down tree split
  (`octSizeTree`), and O(k) closed-form `octClosedForm` with exact equivalence proofs.
* Symbolic-height level-by-level `porsSign`, trace-invariant `porsRootPure` (`porsSign_fst_eq_pure`),
  and canonical zero-padding-checked `porsVerify` (`eval_porsVerify_compressions_le ≤ 111`,
  `porsVerify_honest`).
-/

namespace ShrincsGolfCandidate.W2.Spec
open ShrincsGolf OracleComp

/-! ### `H_msg` digest unpacking -/

/-- 44-bit hypertree/PORS position (bits `0..43` of word 0). -/
def hmsgPos (d : BitVec 256) : BitVec 44 := d.extractLsb' 0 44

/-- 8-bit PoW field (byte `7`, bits `56..63` of word 0). -/
def powVal (d : BitVec 256) : BitVec 8 := d.extractLsb' 56 8

/-- 17-bit PORS leaf index `t ∈ Fin 9`:
`t < 3` in word 1 (`bits 64..114`), `3 ≤ t < 6` in word 2 (`bits 128..178`),
`6 ≤ t < 9` in word 3 (`bits 192..242`). -/
def hmsgForsIdx (d : BitVec 256) (t : Fin 9) : BitVec 17 :=
  if t.val < 3 then
    d.extractLsb' (64 + 17 * t.val) 17
  else if t.val < 6 then
    d.extractLsb' (128 + 17 * (t.val - 3)) 17
  else
    d.extractLsb' (192 + 17 * (t.val - 6)) 17

abbrev hmsgPorsIdx := hmsgForsIdx

/-! ### Canonical insertion sort and strict-sorted check -/

def insSort (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insSort x ys

def sortList : List Nat → List Nat
  | [] => []
  | x :: xs => insSort x (sortList xs)

def strictSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictSorted (b :: rest)

theorem insSort_length (x : Nat) (l : List Nat) : (insSort x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      unfold insSort
      split_ifs <;> simp [ih]

theorem sortList_length (l : List Nat) : (sortList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortList, insSort_length, ih]

theorem insSort_perm (x : Nat) (l : List Nat) : (insSort x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
      unfold insSort
      split_ifs
      · exact List.Perm.refl _
      · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortList_perm (l : List Nat) : (sortList l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insSort_perm x (sortList xs)).trans (List.Perm.cons x ih)

theorem insSort_pairwise_le (x : Nat) {l : List Nat} (hl : l.Pairwise (· ≤ ·)) :
    (insSort x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insSort]
  | cons y ys ih =>
      rw [List.pairwise_cons] at hl
      unfold insSort
      split_ifs with hxy
      · rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hl⟩
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact hxy
        · exact Nat.le_trans hxy (hl.1 z hmem)
      · rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, ih hl.2⟩
        have hmem := (insSort_perm x ys).mem_iff.mp hz
        rcases List.mem_cons.mp hmem with rfl | hys
        · omega
        · exact hl.1 z hys

theorem sortList_pairwise_le (l : List Nat) : (sortList l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih => exact insSort_pairwise_le x ih

theorem strictSorted_iff_pairwise_lt : ∀ l : List Nat,
    strictSorted l = true ↔ l.Pairwise (· < ·)
  | [] => by simp [strictSorted]
  | [a] => by simp [strictSorted]
  | a :: b :: rest => by
      simp only [strictSorted, Bool.and_eq_true, decide_eq_true_eq,
        strictSorted_iff_pairwise_lt (b :: rest), List.pairwise_cons]
      constructor
      · rintro ⟨hab, hb, hrest⟩
        refine ⟨fun z hz => ?_, hb, hrest⟩
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact hab
        · exact Nat.lt_trans hab (hb z hmem)
      · rintro ⟨ha, hb, hrest⟩
        exact ⟨ha b (List.mem_cons_self), hb, hrest⟩

theorem strictSorted_sortList_iff_nodup (l : List Nat) :
    strictSorted (sortList l) = true ↔ l.Nodup := by
  rw [strictSorted_iff_pairwise_lt, ← (sortList_perm l).nodup_iff]
  have hle := sortList_pairwise_le l
  constructor
  · intro hlt
    exact hlt.imp fun h => Nat.ne_of_lt h
  · intro hnd
    have hboth := List.Pairwise.and hle hnd
    exact hboth.imp fun ⟨h1, h2⟩ => Nat.lt_of_le_of_ne h1 h2

/-- Sorted natural-number list of the 9 PORS leaf indices. -/
def porsSorted (idxs : Fin 9 → BitVec 17) : List Nat :=
  sortList (List.ofFn fun t : Fin 9 => (idxs t).toNat)

theorem porsSorted_length (idxs : Fin 9 → BitVec 17) : (porsSorted idxs).length = 9 := by
  simp [porsSorted, sortList_length]

theorem porsSorted_mem_iff (idxs : Fin 9 → BitVec 17) (x : Nat) :
    x ∈ porsSorted idxs ↔ ∃ t : Fin 9, (idxs t).toNat = x := by
  rw [porsSorted, (sortList_perm _).mem_iff, List.mem_ofFn]

theorem porsSorted_lt (idxs : Fin 9 → BitVec 17) {x : Nat} (hx : x ∈ porsSorted idxs) :
    x < 2 ^ 17 := by
  obtain ⟨t, rfl⟩ := (porsSorted_mem_iff idxs x).mp hx
  exact (idxs t).isLt

theorem strictSorted_porsSorted_iff_inj (idxs : Fin 9 → BitVec 17) :
    strictSorted (porsSorted idxs) = true ↔ Function.Injective idxs := by
  rw [porsSorted, strictSorted_sortList_iff_nodup, List.nodup_ofFn]
  constructor
  · intro h a b hab
    exact h (congrArg BitVec.toNat hab)
  · intro h a b hab
    exact h (BitVec.eq_of_toNat_eq hab)

/-! ### Level-by-level Octopus step, top-down tree split, and O(k) closed form -/

/-- One bottom-up Octopus level on a strictly sorted list of active node indices:
returns `(parentIndices, siblingIndices)` in ascending order. -/
def octStep : List Nat → List Nat × List Nat
  | [] => ([], [])
  | [x] => ([x / 2], [x ^^^ 1])
  | x :: y :: rest =>
      if x % 2 == 0 && y == x + 1 then
        let p := octStep rest
        (x / 2 :: p.1, p.2)
      else
        let p := octStep (y :: rest)
        (x / 2 :: p.1, (x ^^^ 1) :: p.2)

/-- Canonical bottom-up list of `(height, sibIdx)` Octopus sibling coordinates across `rem` levels
starting at `lvl` (`lvl = 0` is leaf level). -/
def octAuthCoords (lvl : Nat) : Nat → List Nat → List (Nat × Nat)
  | 0, _ => []
  | rem + 1, cur =>
      let (nextCur, sibs) := octStep cur
      sibs.map (fun s => (lvl, s)) ++ octAuthCoords (lvl + 1) rem nextCur

/-- Exact number of Octopus sibling hashes needed for height `A` and sorted leaves `cur`. -/
def octAuthCount (A : Nat) (cur : List Nat) : Nat :=
  (octAuthCoords 0 A cur).length

/-- Top-down recursive tree-split Octopus size (matches the exact DP recurrence in `Prob/Rates`). -/
def octSizeTree : Nat → List Nat → Nat
  | 0, _ => 0
  | h + 1, xs =>
      let half := 2 ^ h
      let ls := xs.filter (fun x => decide (x < half))
      let rs := (xs.filter (fun x => decide (half ≤ x))).map (· - half)
      if ls.isEmpty && rs.isEmpty then 0
      else if ls.isEmpty then 1 + octSizeTree h rs
      else if rs.isEmpty then 1 + octSizeTree h ls
      else octSizeTree h ls + octSizeTree h rs

/-- Highest set bit index (`floor(log2(x))` for `x > 0`, `0` for `x = 0`). -/
def msbNat (x : Nat) : Nat := Nat.log2 x

/-- Sum of `msbNat (x_i ^^^ x_{i+1})` across adjacent pairs of a sorted list. -/
def adjMsbSum : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => msbNat (a ^^^ b) + adjMsbSum (b :: rest)

/-- O(k) closed-form Octopus sibling count for nonempty strictly sorted leaves in `[0, 2^A)`. -/
def octClosedForm (A : Nat) (xs : List Nat) : Nat :=
  (A + 1 - xs.length) + adjMsbSum xs

/-! ### Exact equivalence: `octAuthCount = octSizeTree = octClosedForm` -/

private theorem nat_xor_one_eq (n : Nat) :
    n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
      simp only [Nat.testBit_zero]
      split_ifs with h
      · simp [h, show (n + 1) % 2 = 1 by omega]
      · simp [show n % 2 = 1 by omega, show (n - 1) % 2 = 0 by omega]
  | succ i =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have h1 : (1 : Nat) / 2 = 0 := rfl
      rw [h1, Nat.zero_testBit, Bool.xor_false]
      split_ifs with h
      · congr 1; omega
      · congr 1; omega

theorem octStep_balance : ∀ l : List Nat,
    (octStep l).2.length + l.length = 2 * (octStep l).1.length
  | [] => by simp [octStep]
  | [x] => by simp [octStep]
  | x :: y :: rest => by
      unfold octStep
      split_ifs
      · have ih := octStep_balance rest
        simp only [List.length_cons] at ih ⊢; omega
      · have ih := octStep_balance (y :: rest)
        simp only [List.length_cons] at ih ⊢; omega

theorem octStep_len_le : ∀ l : List Nat, (octStep l).1.length ≤ l.length
  | [] => by simp [octStep]
  | [x] => by simp [octStep]
  | x :: y :: rest => by
      unfold octStep
      split_ifs
      · have ih := octStep_len_le rest
        simp only [List.length_cons] at ih ⊢; omega
      · have ih := octStep_len_le (y :: rest)
        simp only [List.length_cons] at ih ⊢; omega

theorem octStep_nonempty : ∀ {l : List Nat}, l ≠ [] → (octStep l).1 ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [octStep]
  | _ :: _ :: _, _ => by unfold octStep; split_ifs <;> simp

theorem octStep_fst_mem_div : ∀ {l : List Nat} {p : Nat},
    p ∈ (octStep l).1 → ∃ x ∈ l, p = x / 2
  | [], _, h => by simp [octStep] at h
  | [x], p, h => by simp [octStep] at h; exact ⟨x, List.mem_cons_self, h⟩
  | x :: y :: rest, p, h => by
      unfold octStep at h
      split_ifs at h
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact ⟨x, List.mem_cons_self, rfl⟩
        · obtain ⟨z, hz, rfl⟩ := octStep_fst_mem_div hmem
          exact ⟨z, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz), rfl⟩
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact ⟨x, List.mem_cons_self, rfl⟩
        · obtain ⟨z, hz, rfl⟩ := octStep_fst_mem_div hmem
          exact ⟨z, List.mem_cons_of_mem _ hz, rfl⟩

theorem octStep_snd_lt : ∀ {l : List Nat} {B : Nat} (_hB : B % 2 = 0)
    (_hl : ∀ x ∈ l, x < B) {s : Nat}, s ∈ (octStep l).2 → s < B
  | [], _, _, _, _, h => by simp [octStep] at h
  | [x], B, hB, hl, s, h => by
      simp only [octStep, List.mem_singleton] at h
      subst h
      have hx := hl x List.mem_cons_self
      rw [nat_xor_one_eq]; split_ifs <;> omega
  | x :: y :: rest, B, hB, hl, s, h => by
      unfold octStep at h
      split_ifs at h
      · exact octStep_snd_lt hB (fun z hz => hl z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) h
      · rcases List.mem_cons.mp h with rfl | hmem
        · have hx := hl x List.mem_cons_self
          rw [nat_xor_one_eq]; split_ifs <;> omega
        · exact octStep_snd_lt hB (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hmem

theorem octStep_strictSorted : ∀ {l : List Nat},
    l.Pairwise (· < ·) → (octStep l).1.Pairwise (· < ·)
  | [], _ => by simp [octStep]
  | [_], _ => by simp [octStep]
  | x :: y :: rest, hp => by
      rw [List.pairwise_cons] at hp
      have hyr := hp.2
      rw [List.pairwise_cons] at hyr
      unfold octStep
      split_ifs with hpair
      · simp only [Bool.and_eq_true, beq_iff_eq] at hpair
        rw [List.pairwise_cons]
        refine ⟨fun p hp' => ?_, octStep_strictSorted hyr.2⟩
        obtain ⟨z, hz, rfl⟩ := octStep_fst_mem_div hp'
        have hzy := hyr.1 z hz
        omega
      · rw [List.pairwise_cons]
        refine ⟨fun p hp' => ?_, octStep_strictSorted hp.2⟩
        obtain ⟨z, hz, rfl⟩ := octStep_fst_mem_div hp'
        have hxy := hp.1 y List.mem_cons_self
        rcases List.mem_cons.mp hz with rfl | hzr
        · simp only [Bool.and_eq_true, beq_iff_eq] at hpair
          omega
        · have hyz := hyr.1 z hzr
          omega

private theorem nat_xor_one_add_even (x c : Nat) (hc : c % 2 = 0) :
    (x + c) ^^^ 1 = (x ^^^ 1) + c := by
  rw [nat_xor_one_eq (x + c), nat_xor_one_eq x]
  by_cases hx : x % 2 = 0
  · have hxc : (x + c) % 2 = 0 := by omega
    simp [hx, hxc]; omega
  · have hxc : (x + c) % 2 ≠ 0 := by omega
    simp [hx, hxc]; omega

theorem octStep_map_add (c : Nat) (hc : c % 2 = 0) : ∀ l : List Nat,
    octStep (l.map (· + c)) = ((octStep l).1.map (· + c / 2), (octStep l).2.map (· + c))
  | [] => by simp [octStep]
  | [x] => by
      simp only [List.map_cons, List.map_nil, octStep, Prod.mk.injEq, List.cons.injEq, and_true]
      exact ⟨by omega, nat_xor_one_add_even x c hc⟩
  | x :: y :: rest => by
      simp only [List.map_cons, octStep]
      have h1 : (x + c) % 2 = x % 2 := by omega
      have h2 : (y + c == x + c + 1) = (y == x + 1) := by
        by_cases h : y = x + 1
        · subst h
          have heq : x + 1 + c = x + c + 1 := by omega
          simp [heq]
        · have hne : y + c ≠ x + c + 1 := by omega
          simp [h, hne]
      rw [h1, h2]
      split_ifs
      · have ih := octStep_map_add c hc rest
        simp only [ih, List.map_cons, Prod.mk.injEq, List.cons.injEq, and_true]
        omega
      · have ih := octStep_map_add c hc (y :: rest)
        simp only [List.map_cons] at ih
        simp only [ih, List.map_cons, Prod.mk.injEq, List.cons.injEq, and_true]
        exact ⟨by omega, nat_xor_one_add_even x c hc⟩

theorem octStep_append_split {M : Nat} (hM : M % 2 = 0) :
    ∀ (ls rs : List Nat), (∀ x ∈ ls, x < M) → (∀ y ∈ rs, M ≤ y) →
      octStep (ls ++ rs) = ((octStep ls).1 ++ (octStep rs).1, (octStep ls).2 ++ (octStep rs).2)
  | [], rs, _, _ => by simp [octStep]
  | [x], [], _, _ => by simp [octStep]
  | [x], y :: rs', hls, hrs => by
      have hx : x < M := hls x List.mem_cons_self
      have hy : M ≤ y := hrs y List.mem_cons_self
      have hne : ¬ (x % 2 = 0 ∧ y = x + 1) := by omega
      simp only [List.singleton_append, octStep, Bool.and_eq_true, beq_iff_eq, hne, ↓reduceIte]
  | x :: y :: ls', rs, hls, hrs => by
      simp only [List.cons_append, octStep]
      split_ifs
      · have ih := octStep_append_split hM ls' rs
          (fun z hz => hls z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) hrs
        simp [ih]
      · have ih := octStep_append_split hM (y :: ls') rs
          (fun z hz => hls z (List.mem_cons_of_mem _ hz)) hrs
        simp only [List.cons_append] at ih
        simp [ih]

theorem octAuthCoords_length_shift (lvl rem : Nat) (cur : List Nat) :
    (octAuthCoords lvl rem cur).length = (octAuthCoords 0 rem cur).length := by
  induction rem generalizing lvl cur with
  | zero => simp [octAuthCoords]
  | succ rem ih =>
      simp only [octAuthCoords, List.length_append, List.length_map]
      rw [ih (lvl + 1), ih 1]

theorem octAuthCount_succ (h : Nat) (cur : List Nat) :
    octAuthCount (h + 1) cur = (octStep cur).2.length + octAuthCount h (octStep cur).1 := by
  unfold octAuthCount
  simp only [octAuthCoords, List.length_append, List.length_map, octAuthCoords_length_shift]

theorem octAuthCount_succ_right (h : Nat) (cur : List Nat) :
    octAuthCount (h + 1) cur =
      octAuthCount h cur + (octStep (Nat.iterate (fun u => (octStep u).1) h cur)).2.length := by
  induction h generalizing cur with
  | zero => simp [octAuthCount, octAuthCoords]
  | succ h ih =>
      rw [octAuthCount_succ (h + 1) cur, octAuthCount_succ h cur, ih (octStep cur).1]
      simp only [Function.iterate_succ_apply]
      omega

private theorem div_two_mod_pow2 {h c : Nat} (hc : c % 2 ^ (h + 1) = 0) :
    c % 2 = 0 ∧ (c / 2) % 2 ^ h = 0 := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hc
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ, mul_comm]
  have hc2 : c = 2 * (2 ^ h * q) := by rw [hq, hpow, mul_assoc]
  refine ⟨by omega, ?_⟩
  have hdiv : c / 2 = 2 ^ h * q := by omega
  rw [hdiv, Nat.mul_mod_right]

theorem octAuthCount_map_add (h c : Nat) (hc : c % 2 ^ h = 0) :
    ∀ cur : List Nat, octAuthCount h (cur.map (· + c)) = octAuthCount h cur := by
  induction h generalizing c with
  | zero => intro cur; simp [octAuthCount, octAuthCoords]
  | succ h ih =>
      intro cur
      obtain ⟨hc2, hcdiv⟩ := div_two_mod_pow2 hc
      rw [octAuthCount_succ, octAuthCount_succ, octStep_map_add c hc2, List.length_map,
        ih (c / 2) hcdiv]

theorem octAuthCount_append_split (h : Nat) :
    ∀ (ls rs : List Nat), (∀ x ∈ ls, x < 2 ^ h) → (∀ y ∈ rs, 2 ^ h ≤ y) →
      octAuthCount h (ls ++ rs) = octAuthCount h ls + octAuthCount h rs := by
  induction h with
  | zero => intro ls rs _ _; simp [octAuthCount, octAuthCoords]
  | succ h ih =>
      intro ls rs hls hrs
      have hM : 2 ^ (h + 1) % 2 = 0 := by rw [pow_succ]; omega
      rw [octAuthCount_succ, octAuthCount_succ, octAuthCount_succ,
        octStep_append_split hM ls rs hls hrs, List.length_append]
      have hls' : ∀ p ∈ (octStep ls).1, p < 2 ^ h := fun p hp => by
        obtain ⟨x, hx, rfl⟩ := octStep_fst_mem_div hp
        have := hls x hx; rw [pow_succ] at this; omega
      have hrs' : ∀ p ∈ (octStep rs).1, 2 ^ h ≤ p := fun p hp => by
        obtain ⟨y, hy, rfl⟩ := octStep_fst_mem_div hp
        have := hrs y hy; rw [pow_succ] at this; omega
      rw [ih _ _ hls' hrs']
      omega

theorem pairwise_split_at (M : Nat) : ∀ {xs : List Nat}, xs.Pairwise (· < ·) →
    xs = xs.filter (fun x => decide (x < M)) ++ xs.filter (fun x => decide (M ≤ x))
  | [], _ => rfl
  | x :: rest, hp => by
      rw [List.pairwise_cons] at hp
      by_cases hx : x < M
      · simp only [List.filter_cons, decide_eq_true hx, ↓reduceIte,
          decide_eq_false (show ¬ M ≤ x by omega), List.cons_append]
        exact congrArg (x :: ·) (pairwise_split_at M hp.2)
      · have hall_ge : ∀ z ∈ rest, M ≤ z := fun z hz => by have := hp.1 z hz; omega
        have hfl : rest.filter (fun z => decide (z < M)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz; simp [show ¬ z < M by have := hall_ge z hz; omega]
        have hfr : rest.filter (fun z => decide (M ≤ z)) = rest := by
          rw [List.filter_eq_self]
          intro z hz; simp [hall_ge z hz]
        simp [hx, show M ≤ x by omega, hfl, hfr]

private theorem iter_octStep_singleton_zero :
    ∀ (k : Nat) (l : List Nat), l.Pairwise (· < ·) → l ≠ [] → (∀ x ∈ l, x < 2 ^ k) →
      Nat.iterate (fun u => (octStep u).1) k l = [0]
  | 0, l, hp, hne, hlt => by
      cases l with
      | nil => exact absurd rfl hne
      | cons a rest =>
          have ha : a = 0 := by have := hlt a List.mem_cons_self; omega
          cases rest with
          | nil => simp [ha]
          | cons b _ =>
              rw [List.pairwise_cons] at hp
              have := hp.1 b List.mem_cons_self
              have := hlt b (List.mem_cons_of_mem _ List.mem_cons_self); omega
  | k + 1, l, hp, hne, hlt => by
      rw [Function.iterate_succ_apply]
      refine iter_octStep_singleton_zero k (octStep l).1 (octStep_strictSorted hp)
        (octStep_nonempty hne) (fun p hp' => ?_)
      obtain ⟨x, hx, rfl⟩ := octStep_fst_mem_div hp'
      have := hlt x hx; rw [pow_succ] at this; omega

private theorem iter_octStep_map_add :
    ∀ (k c : Nat) (_hc : c % 2 ^ k = 0) (l : List Nat),
      Nat.iterate (fun u => (octStep u).1) k (l.map (· + c)) =
        (Nat.iterate (fun u => (octStep u).1) k l).map (· + c / 2 ^ k)
  | 0, c, _, l => by simp
  | k + 1, c, hc, l => by
      obtain ⟨hc2, hcdiv⟩ := div_two_mod_pow2 hc
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        octStep_map_add c hc2, iter_octStep_map_add k (c / 2) hcdiv]
      rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ, mul_comm]]

private theorem iter_octStep_both :
    ∀ (k : Nat) (a b : List Nat),
      a.Pairwise (· < ·) → b.Pairwise (· < ·) → a ≠ [] → b ≠ [] →
      (∀ x ∈ a, x < 2 ^ k) → (∀ y ∈ b, y < 2 ^ k) →
      Nat.iterate (fun u => (octStep u).1) k (a ++ b.map (· + 2 ^ k)) = [0, 1]
  | 0, a, b, hpa, hpb, hnea, hneb, hlta, hltb => by
      have ha := iter_octStep_singleton_zero 0 a hpa hnea hlta
      have hb := iter_octStep_singleton_zero 0 b hpb hneb hltb
      simp only [Function.iterate_zero, id_eq] at ha hb
      simp [ha, hb]
  | k + 1, a, b, hpa, hpb, hnea, hneb, hlta, hltb => by
      rw [Function.iterate_succ_apply]
      have hM : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
      rw [octStep_append_split hM a (b.map (· + 2 ^ (k + 1))) hlta
        (fun y hy => by rcases List.mem_map.mp hy with ⟨z, _, rfl⟩; omega)]
      rw [octStep_map_add (2 ^ (k + 1)) hM b]
      have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
      rw [hdiv]
      refine iter_octStep_both k (octStep a).1 (octStep b).1
        (octStep_strictSorted hpa) (octStep_strictSorted hpb)
        (octStep_nonempty hnea) (octStep_nonempty hneb) ?_ ?_
      · intro p hp; obtain ⟨x, hx, rfl⟩ := octStep_fst_mem_div hp
        have := hlta x hx; rw [pow_succ] at this; omega
      · intro p hp; obtain ⟨y, hy, rfl⟩ := octStep_fst_mem_div hp
        have := hltb y hy; rw [pow_succ] at this; omega

theorem octAuthCount_nil (h : Nat) : octAuthCount h [] = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [octAuthCount_succ]; simp [octStep, ih]

/-- **Exact equivalence 1:** level-by-level `octAuthCount` equals top-down `octSizeTree`
for every strictly sorted list in `[0, 2^h)`. -/
theorem octAuthCount_eq_octSizeTree :
    ∀ (h : Nat) (xs : List Nat), xs.Pairwise (· < ·) → (∀ x ∈ xs, x < 2 ^ h) →
      octAuthCount h xs = octSizeTree h xs
  | 0, xs, _, _ => by simp [octAuthCount, octAuthCoords, octSizeTree]
  | h + 1, xs, hp, hlt => by
      unfold octSizeTree
      dsimp only
      set half := 2 ^ h
      set ls := xs.filter (fun x => decide (x < half))
      set rs0 := xs.filter (fun x => decide (half ≤ x))
      set rs := rs0.map (· - half)
      change octAuthCount (h + 1) xs =
        if ls.isEmpty && rs.isEmpty then 0
        else if ls.isEmpty then 1 + octSizeTree h rs
        else if rs.isEmpty then 1 + octSizeTree h ls
        else octSizeTree h ls + octSizeTree h rs
      have hsplit : xs = ls ++ rs0 := pairwise_split_at half hp
      have hrs_map : rs0 = rs.map (· + half) := by
        simp only [rs, List.map_map]
        have hcongr := List.map_congr_left (l := rs0) (f := (· + half) ∘ (· - half)) (g := id)
          (fun y hy => by
            dsimp only [Function.comp_apply, id_eq]
            have hge : half ≤ y := of_decide_eq_true (List.mem_filter.mp hy).2
            exact Nat.sub_add_cancel hge)
        simpa [List.map_id] using hcongr.symm
      have hpl : ls.Pairwise (· < ·) := hp.filter _
      have hpr0 : rs0.Pairwise (· < ·) := hp.filter _
      have hpr : rs.Pairwise (· < ·) := by
        simp only [rs]
        rw [List.pairwise_map]
        refine hpr0.imp_of_mem fun {a b} ha hb hab => ?_
        have ha' : half ≤ a := of_decide_eq_true (List.mem_filter.mp ha).2
        have hb' : half ≤ b := of_decide_eq_true (List.mem_filter.mp hb).2
        omega
      have hltl : ∀ x ∈ ls, x < half := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
      have hltr : ∀ y ∈ rs, y < half := fun y hy => by
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        have hz1 := hlt z (List.mem_filter.mp hz).1
        have hz2 : half ≤ z := of_decide_eq_true (List.mem_filter.mp hz).2
        have : 2 ^ (h + 1) = half + half := by simp only [half, pow_succ]; omega
        omega
      by_cases hls_nil : ls.isEmpty
      · have hls_eq : ls = [] := List.isEmpty_iff.mp hls_nil
        by_cases hrs_nil : rs.isEmpty
        · have hrs_eq : rs = [] := List.isEmpty_iff.mp hrs_nil
          have hxs_eq : xs = [] := by rw [hsplit, hls_eq, hrs_map, hrs_eq]; rfl
          simp [hxs_eq, hls_nil, hrs_nil, octAuthCount_nil]
        · have hrs_ne : rs ≠ [] := fun h' => hrs_nil (List.isEmpty_iff.mpr h')
          have hxs_eq : xs = rs.map (· + half) := by rw [hsplit, hls_eq, hrs_map]; rfl
          simp only [hls_nil, hrs_nil, Bool.and_false, ↓reduceIte]
          rw [hxs_eq, octAuthCount_succ_right, octAuthCount_map_add h half (Nat.mod_self _),
            iter_octStep_map_add h half (Nat.mod_self _),
            iter_octStep_singleton_zero h rs hpr hrs_ne hltr,
            octAuthCount_eq_octSizeTree h rs hpr hltr]
          simp [octStep, Nat.add_comm]
      · have hls_ne : ls ≠ [] := fun h' => hls_nil (List.isEmpty_iff.mpr h')
        by_cases hrs_nil : rs.isEmpty
        · have hrs_eq : rs = [] := List.isEmpty_iff.mp hrs_nil
          have hxs_eq : xs = ls := by rw [hsplit, hrs_map, hrs_eq]; simp
          simp only [hls_nil, hrs_nil, Bool.false_and, ↓reduceIte]
          rw [hxs_eq, octAuthCount_succ_right, iter_octStep_singleton_zero h ls hpl hls_ne hltl,
            octAuthCount_eq_octSizeTree h ls hpl hltl]
          simp [octStep, Nat.add_comm]
        · have hrs_ne : rs ≠ [] := fun h' => hrs_nil (List.isEmpty_iff.mpr h')
          have hxs_eq : xs = ls ++ rs.map (· + half) := by rw [hsplit, hrs_map]
          simp only [hls_nil, hrs_nil, Bool.false_and, ↓reduceIte]
          rw [hxs_eq, octAuthCount_succ_right,
            iter_octStep_both h ls rs hpl hpr hls_ne hrs_ne hltl hltr,
            octAuthCount_append_split h ls (rs.map (· + half)) hltl
              (fun y hy => by rcases List.mem_map.mp hy with ⟨z, _, rfl⟩; omega),
            octAuthCount_map_add h half (Nat.mod_self _),
            octAuthCount_eq_octSizeTree h ls hpl hltl,
            octAuthCount_eq_octSizeTree h rs hpr hltr]
          simp [octStep]

/-! ### Closed-form `octClosedForm = octSizeTree` -/

private theorem testBit_add_pow2 {h x : Nat} (hx : x < 2 ^ h) (i : Nat) :
    (x + 2 ^ h).testBit i = if i = h then true else x.testBit i := by
  by_cases hi : i = h
  · subst hi
    rw [if_pos rfl, Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (Nat.two_pow_pos i),
      Nat.div_eq_of_lt hx]
    simp
  · rw [if_neg hi]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hpow : 2 ^ h = 2 ^ i * (2 * 2 ^ (h - i - 1)) := by
        rw [← pow_succ', ← pow_add, show i + (h - i - 1 + 1) = h by omega]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]
    · have hle : 2 ^ (h + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : x + 2 ^ h < 2 ^ i := by have : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; omega
                                        omega
      have h2 : x < 2 ^ i := by omega
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private theorem xor_add_pow2 {h a b : Nat} (ha : a < 2 ^ h) (hb : b < 2 ^ h) :
    (a + 2 ^ h) ^^^ (b + 2 ^ h) = a ^^^ b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_xor, testBit_add_pow2 ha i, testBit_add_pow2 hb i]
  by_cases hi : i = h
  · subst hi
    simp [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]
  · simp [hi]

private theorem msbNat_cross {h a b : Nat} (ha : a < 2 ^ h) (hb : b < 2 ^ h) :
    msbNat (a ^^^ (b + 2 ^ h)) = h := by
  unfold msbNat
  have hge : 2 ^ h ≤ a ^^^ (b + 2 ^ h) := by
    by_contra hlt
    have hfalse := Nat.testBit_lt_two_pow (show a ^^^ (b + 2 ^ h) < 2 ^ h by omega)
    rw [Nat.testBit_xor, Nat.testBit_lt_two_pow ha, testBit_add_pow2 hb h, if_pos rfl] at hfalse
    simp at hfalse
  have hlt : a ^^^ (b + 2 ^ h) < 2 ^ (h + 1) := by
    have hb2 : b + 2 ^ h < 2 ^ (h + 1) := by rw [pow_succ]; omega
    have ha2 : a < 2 ^ (h + 1) := Nat.lt_trans ha (by rw [pow_succ]; omega)
    exact Nat.xor_lt_two_pow ha2 hb2
  have hne : a ^^^ (b + 2 ^ h) ≠ 0 := by have := Nat.two_pow_pos h; omega
  have h1 : h ≤ Nat.log2 (a ^^^ (b + 2 ^ h)) := (Nat.le_log2 hne).mpr hge
  have h2 : Nat.log2 (a ^^^ (b + 2 ^ h)) < h + 1 := (Nat.log2_lt hne).mpr hlt
  omega

private theorem adjMsbSum_map_add (h : Nat) :
    ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ h) →
      adjMsbSum (l.map (· + 2 ^ h)) = adjMsbSum l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hl => by
      simp only [List.map_cons, adjMsbSum]
      rw [xor_add_pow2 (hl a List.mem_cons_self) (hl b (List.mem_cons_of_mem _ List.mem_cons_self))]
      have ih := adjMsbSum_map_add h (b :: rest) (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      simp only [List.map_cons] at ih
      rw [ih]

private theorem adjMsbSum_append :
    ∀ (ls : List Nat) (r0 : Nat) (rs : List Nat) (hne : ls ≠ []),
      adjMsbSum (ls ++ r0 :: rs) =
        adjMsbSum ls + msbNat (ls.getLast hne ^^^ r0) + adjMsbSum (r0 :: rs)
  | [], _, _, hne => absurd rfl hne
  | [a], r0, rs, _ => by simp [adjMsbSum]
  | a :: b :: rest, r0, rs, _ => by
      simp only [List.cons_append, adjMsbSum]
      have ih := adjMsbSum_append (b :: rest) r0 rs (List.cons_ne_nil b rest)
      simp only [List.cons_append] at ih
      rw [ih, List.getLast_cons (List.cons_ne_nil b rest)]
      omega

private theorem pairwise_len_le_pow2 :
    ∀ (h : Nat) (l : List Nat), l.Pairwise (· < ·) → (∀ x ∈ l, x < 2 ^ h) → l.length ≤ 2 ^ h := by
  intro h l hp hlt
  have hnd : l.Nodup := hp.imp fun h => Nat.ne_of_lt h
  have hsub : l.toFinset ⊆ Finset.range (2 ^ h) := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_range.mpr (hlt x hx)
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range (2 ^ h)).card := Finset.card_le_card hsub
    _ = 2 ^ h := Finset.card_range _

/-- **Exact equivalence 2 (subtraction-free):** for every nonempty strictly sorted list in `[0, 2^h)`,
`octSizeTree h xs + xs.length = h + 1 + adjMsbSum xs`. -/
theorem octSizeTree_add_len :
    ∀ (h : Nat) (xs : List Nat), xs.Pairwise (· < ·) → xs ≠ [] →
      (∀ x ∈ xs, x < 2 ^ h) →
      octSizeTree h xs + xs.length = h + 1 + adjMsbSum xs
  | 0, xs, hp, hne, hlt => by
      have hx : xs = [0] := by
        cases xs with
        | nil => exact absurd rfl hne
        | cons a rest =>
            have ha : a = 0 := by have := hlt a List.mem_cons_self; omega
            cases rest with
            | nil => simp [ha]
            | cons b _ =>
                rw [List.pairwise_cons] at hp
                have := hp.1 b List.mem_cons_self
                have := hlt b (List.mem_cons_of_mem _ List.mem_cons_self); omega
      simp [hx, adjMsbSum, octSizeTree]
  | h + 1, xs, hp, hne, hlt => by
      unfold octSizeTree
      dsimp only
      set half := 2 ^ h
      set ls := xs.filter (fun x => decide (x < half))
      set rs0 := xs.filter (fun x => decide (half ≤ x))
      set rs := rs0.map (· - half)
      change (if ls.isEmpty && rs.isEmpty then 0
        else if ls.isEmpty then 1 + octSizeTree h rs
        else if rs.isEmpty then 1 + octSizeTree h ls
        else octSizeTree h ls + octSizeTree h rs) + xs.length = h + 1 + 1 + adjMsbSum xs
      have hsplit : xs = ls ++ rs0 := pairwise_split_at half hp
      have hrs_map : rs0 = rs.map (· + half) := by
        simp only [rs, List.map_map]
        have hcongr := List.map_congr_left (l := rs0) (f := (· + half) ∘ (· - half)) (g := id)
          (fun y hy => by
            dsimp only [Function.comp_apply, id_eq]
            have hge : half ≤ y := of_decide_eq_true (List.mem_filter.mp hy).2
            exact Nat.sub_add_cancel hge)
        simpa [List.map_id] using hcongr.symm
      have hpl : ls.Pairwise (· < ·) := hp.filter _
      have hpr0 : rs0.Pairwise (· < ·) := hp.filter _
      have hpr : rs.Pairwise (· < ·) := by
        simp only [rs]; rw [List.pairwise_map]
        refine hpr0.imp_of_mem fun {a b} ha hb hab => ?_
        have ha' : half ≤ a := of_decide_eq_true (List.mem_filter.mp ha).2
        have hb' : half ≤ b := of_decide_eq_true (List.mem_filter.mp hb).2
        omega
      have hltl : ∀ x ∈ ls, x < half := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
      have hltr : ∀ y ∈ rs, y < half := fun y hy => by
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        have hz1 := hlt z (List.mem_filter.mp hz).1
        have hz2 : half ≤ z := of_decide_eq_true (List.mem_filter.mp hz).2
        have : 2 ^ (h + 1) = half + half := by simp only [half, pow_succ]; omega
        omega
      cases hls_nil : ls.isEmpty
      · have hls_ne : ls ≠ [] := fun h' => by simp [h'] at hls_nil
        cases hrs_nil : rs.isEmpty
        · have hrs_ne : rs ≠ [] := fun h' => by simp [h'] at hrs_nil
          have hxs_eq : xs = ls ++ rs.map (· + half) := by rw [hsplit, hrs_map]
          simp only [hls_nil, hrs_nil, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have ihl := octSizeTree_add_len h ls hpl hls_ne hltl
          have ihr := octSizeTree_add_len h rs hpr hrs_ne hltr
          obtain ⟨r0, rrest, hrs_cons⟩ := List.exists_cons_of_ne_nil hrs_ne
          have hmap_cons : rs.map (· + half) = (r0 + half) :: rrest.map (· + half) := by
            rw [hrs_cons]; rfl
          have hxs_eq' : xs = ls ++ (r0 + half) :: rrest.map (· + half) := by
            rw [hxs_eq, hmap_cons]
          have hr0_lt : r0 < half := hltr r0 (by rw [hrs_cons]; exact List.mem_cons_self)
          have hlast_lt : ls.getLast hls_ne < half := hltl _ (List.getLast_mem hls_ne)
          have hadj : adjMsbSum xs = adjMsbSum ls + h + adjMsbSum rs := by
            rw [hxs_eq', adjMsbSum_append ls (r0 + half) (rrest.map (· + half)) hls_ne,
              msbNat_cross hlast_lt hr0_lt, ← hmap_cons, adjMsbSum_map_add h rs hltr]
          have hlen : xs.length = ls.length + rs.length := by
            rw [hxs_eq, List.length_append, List.length_map]
          omega
        · have hrs_eq : rs = [] := List.isEmpty_iff.mp hrs_nil
          have hxs_eq : xs = ls := by rw [hsplit, hrs_map, hrs_eq]; simp
          simp only [hls_nil, hrs_nil, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have ih := octSizeTree_add_len h ls hpl hls_ne hltl
          rw [hxs_eq]; omega
      · have hls_eq : ls = [] := List.isEmpty_iff.mp hls_nil
        cases hrs_nil : rs.isEmpty
        · have hrs_ne : rs ≠ [] := fun h' => by simp [h'] at hrs_nil
          have hxs_eq : xs = rs.map (· + half) := by rw [hsplit, hls_eq, hrs_map]; rfl
          simp only [hls_nil, hrs_nil, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          have ih := octSizeTree_add_len h rs hpr hrs_ne hltr
          rw [hxs_eq, List.length_map, adjMsbSum_map_add h rs hltr]
          omega
        · have hrs_eq : rs = [] := List.isEmpty_iff.mp hrs_nil
          have hxs_eq : xs = [] := by rw [hsplit, hls_eq, hrs_map, hrs_eq]; rfl
          exact absurd hxs_eq hne

theorem octClosedForm_eq_octSizeTree {h : Nat} {xs : List Nat}
    (hp : xs.Pairwise (· < ·)) (hne : xs ≠ []) (hlt : ∀ x ∈ xs, x < 2 ^ h)
    (hlen : xs.length ≤ h + 1) :
    octClosedForm h xs = octSizeTree h xs := by
  have h1 := octSizeTree_add_len h xs hp hne hlt
  unfold octClosedForm
  omega

theorem octClosedForm_eq_octAuthCount {h : Nat} {xs : List Nat}
    (hp : xs.Pairwise (· < ·)) (hne : xs ≠ []) (hlt : ∀ x ∈ xs, x < 2 ^ h)
    (hlen : xs.length ≤ h + 1) :
    octClosedForm h xs = octAuthCount h xs := by
  rw [octClosedForm_eq_octSizeTree hp hne hlt hlen, octAuthCount_eq_octSizeTree h xs hp hlt]

/-! ### Joint `H_msg` PoW + PORS+FP acceptance predicate & bounded grinding -/

/-- Index-only PORS+FP predicate: 9 leaf indices are pairwise distinct and have Octopus size `≤ 94`. -/
def porsIdxGood (idxs : Fin 9 → BitVec 17) : Bool :=
  let s := porsSorted idxs
  strictSorted s && decide (octClosedForm PORS_A s ≤ PORS_MAX_AUTH)

/-- Joint `H_msg` acceptance predicate: 8-bit PoW `< 78` AND valid PORS+FP indices. -/
def powGood (d : BitVec 256) : Bool :=
  decide ((powVal d).toNat < POW_THRESH) && porsIdxGood (hmsgForsIdx d)

theorem powGood_iff (d : BitVec 256) :
    powGood d = true ↔ (powVal d).toNat < POW_THRESH ∧ porsIdxGood (hmsgForsIdx d) = true := by
  unfold powGood
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem porsIdxGood_iff (idxs : Fin 9 → BitVec 17) :
    porsIdxGood idxs = true ↔
      Function.Injective idxs ∧ octAuthCount PORS_A (porsSorted idxs) ≤ PORS_MAX_AUTH := by
  unfold porsIdxGood
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, strictSorted_porsSorted_iff_inj]
  constructor
  · rintro ⟨hinj, hle⟩
    have hp := (strictSorted_iff_pairwise_lt _).mp ((strictSorted_porsSorted_iff_inj idxs).mpr hinj)
    have hne : porsSorted idxs ≠ [] := by intro h; have := porsSorted_length idxs; simp [h] at this
    have hlen : (porsSorted idxs).length ≤ PORS_A + 1 := by rw [porsSorted_length]; decide
    have hlt : ∀ x ∈ porsSorted idxs, x < 2 ^ PORS_A := fun _ hx => porsSorted_lt idxs hx
    rw [octClosedForm_eq_octAuthCount hp hne hlt hlen] at hle
    exact ⟨hinj, hle⟩
  · rintro ⟨hinj, hle⟩
    have hp := (strictSorted_iff_pairwise_lt _).mp ((strictSorted_porsSorted_iff_inj idxs).mpr hinj)
    have hne : porsSorted idxs ≠ [] := by intro h; have := porsSorted_length idxs; simp [h] at this
    have hlen : (porsSorted idxs).length ≤ PORS_A + 1 := by rw [porsSorted_length]; decide
    have hlt : ∀ x ∈ porsSorted idxs, x < 2 ^ PORS_A := fun _ hx => porsSorted_lt idxs hx
    rw [octClosedForm_eq_octAuthCount hp hne hlt hlen]
    exact ⟨hinj, hle⟩

def powGrindLoop (msg : Message) (r : Bytes 17) :
    Nat → Nat → OracleComp HashSpec (Option (Bytes 4 × BitVec 256) × Nat)
  | 0, _ => pure (none, 0)
  | rem + 1, ctr => do
      let ctrBv : Bytes 4 := BitVec.ofNat 32 ctr
      let d ← hashHmsg ctrBv msg r
      if powGood d then
        pure (some (ctrBv, d), 1)
      else do
        let (res, n) ← powGrindLoop msg r rem (ctr + 1)
        pure (res, n + 1)

def powGrind (msg : Message) (r : Bytes 17) :
    OracleComp HashSpec (Option (Bytes 4 × BitVec 256) × Nat) :=
  powGrindLoop msg r T_POW 0

theorem eval_powGrindLoop_some (H : Hash) (msg : Message) (r : Bytes 17) :
    ∀ (rem ctr : Nat) (c : Bytes 4) (d : BitVec 256),
      (evalWithAnswerFn H (powGrindLoop msg r rem ctr)).1 = some (c, d) →
      evalWithAnswerFn H (hashHmsg c msg r) = d ∧ powGood d = true
  | 0, _, _, _, h => by simp [powGrindLoop] at h
  | rem + 1, ctr, c, d, h => by
      simp only [powGrindLoop, evalWithAnswerFn_bind] at h
      split_ifs at h with hg
      · simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hg⟩
      · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at h
        exact eval_powGrindLoop_some H msg r rem (ctr + 1) c d h

theorem eval_powGrindLoop_ctr (H : Hash) (msg : Message) (r : Bytes 17) :
    ∀ (rem ctr : Nat) (c : Bytes 4) (d : BitVec 256),
      (evalWithAnswerFn H (powGrindLoop msg r rem ctr)).1 = some (c, d) →
      ∃ n, n < ctr + rem ∧ c = BitVec.ofNat 32 n
  | 0, _, _, _, h => by simp [powGrindLoop] at h
  | rem + 1, ctr, c, d, h => by
      simp only [powGrindLoop, evalWithAnswerFn_bind] at h
      split_ifs at h with hg
      · simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨ctr, by omega, h.1.symm⟩
      · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at h
        obtain ⟨n, hn, hc⟩ := eval_powGrindLoop_ctr H msg r rem (ctr + 1) c d h
        exact ⟨n, by omega, hc⟩

theorem eval_powGrind_ctr_lt (H : Hash) (msg : Message) (r : Bytes 17) (c : Bytes 4)
    (d : BitVec 256) (h : (evalWithAnswerFn H (powGrind msg r)).1 = some (c, d)) :
    c.toNat < 2 ^ 26 := by
  obtain ⟨n, hn, rfl⟩ := eval_powGrindLoop_ctr H msg r T_POW 0 c d h
  have hT : T_POW < 2 ^ 26 := t_pow_lt_u26
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

/-! ### PORS+FP signature structure (`1,648 B` = `9 × 16` leaves + `94 × 16` auth slots) -/

/-- PORS+FP signature (`1,648 B`): 9 leaf secrets in sorted index order + 94 Octopus auth slots
(trailing slots `j ≥ octAuthCount` are required to be `0#128`). -/
structure ForsSig where
  skVals : Fin PORS_K → Bytes 16
  auth : Fin PORS_MAX_AUTH → Bytes 16
  deriving DecidableEq

abbrev PorsSig := ForsSig

/-! ### Symbolic-height level-by-level PORS+FP signing (`327,679` compressions) -/

/-- Phase 1 of PORS tree build: generate `rem` leaf pairs starting at pair index `p`,
returning `(skMap, leafMap)` for all leaves generated. Query order matches RV64IM Loop 1:
for each `p`: `qPrf2Pors p`, `qPorsLeaf (2*p)`, `qPorsLeaf (2*p+1)`. -/
def porsGenPairs (pos : BitVec 44) (sk : SecretKey) :
    (rem p : Nat) → (Nat → Bytes 16) → (Nat → Bytes 16) →
    OracleComp HashSpec ((Nat → Bytes 16) × (Nat → Bytes 16))
  | 0, _, sks, leaves => pure (sks, leaves)
  | rem + 1, p, sks, leaves => do
      let (s0, s1) ← hashPrf2Pors pos p sk
      let l0 ← hashPorsLeaf pos (2 * p) s0
      let l1 ← hashPorsLeaf pos (2 * p + 1) s1
      let sks' : Nat → Bytes 16 := fun idx =>
        if idx == 2 * p then s0 else if idx == 2 * p + 1 then s1 else sks idx
      let leaves' : Nat → Bytes 16 := fun idx =>
        if idx == 2 * p then l0 else if idx == 2 * p + 1 then l1 else leaves idx
      porsGenPairs pos sk rem (p + 1) sks' leaves'

/-- Phase 2 inner loop: fold `rem` adjacent node pairs at Merkle height `height` (`1..17`),
starting at node index `j`. -/
def porsFoldPairs (pos : BitVec 44) (height : Nat) (nodes : Nat → Bytes 16) :
    (rem j : Nat) → (Nat → Bytes 16) → OracleComp HashSpec (Nat → Bytes 16)
  | 0, _, out => pure out
  | rem + 1, j, out => do
      let parent ← hashPorsNode pos height j (nodes (2 * j)) (nodes (2 * j + 1))
      let out' : Nat → Bytes 16 := fun idx => if idx == j then parent else out idx
      porsFoldPairs pos height nodes rem (j + 1) out'

/-- Phase 2 outer loop: across `rem` Merkle levels (`height = lvl + 1`), harvest Octopus siblings
from `nodes` according to `octStep cur` and fold `nodes` to the next level. -/
def porsFoldLevels (pos : BitVec 44) :
    (rem lvl width : Nat) → (Nat → Bytes 16) → List Nat → List (Bytes 16) →
    OracleComp HashSpec (Bytes 16 × List (Bytes 16))
  | 0, _, _, nodes, _, authAcc => pure (nodes 0, authAcc)
  | rem + 1, lvl, width, nodes, cur, authAcc => do
      let (nextCur, sibs) := octStep cur
      let authAcc' := authAcc ++ sibs.map nodes
      let nextNodes ← porsFoldPairs pos (lvl + 1) nodes width 0 (fun _ => 0#128)
      porsFoldLevels pos rem (lvl + 1) (width / 2) nextNodes nextCur authAcc'

/-- Pure root-only outer loop (independent of `cur` and `idxs`), for trace-invariance proofs. -/
def porsFoldLevelsPure (pos : BitVec 44) :
    (rem lvl width : Nat) → (Nat → Bytes 16) → OracleComp HashSpec (Bytes 16)
  | 0, _, _, nodes => pure (nodes 0)
  | rem + 1, lvl, width, nodes => do
      let nextNodes ← porsFoldPairs pos (lvl + 1) nodes width 0 (fun _ => 0#128)
      porsFoldLevelsPure pos rem (lvl + 1) (width / 2) nextNodes

theorem porsFoldLevels_fst_eq_pure (pos : BitVec 44) (rem : Nat) :
    ∀ (lvl width : Nat) (nodes : Nat → Bytes 16) (cur : List Nat) (authAcc : List (Bytes 16)),
      Prod.fst <$> porsFoldLevels pos rem lvl width nodes cur authAcc =
        porsFoldLevelsPure pos rem lvl width nodes := by
  induction rem with
  | zero => intro _ _ _ _ _; simp [porsFoldLevels, porsFoldLevelsPure]
  | succ rem ih =>
      intro lvl width nodes cur authAcc
      simp only [porsFoldLevels, porsFoldLevelsPure, map_bind]
      exact bind_congr fun nextNodes => ih (lvl + 1) (width / 2) nextNodes (octStep cur).1 _

/-- Generic symbolic-height PORS+FP signing (keep height symbolic in proofs so Lean never unfolds `2^17`). -/
def porsSignGen (h : Nat) (pos : BitVec 44) (sortedIdxs : List Nat) (sk : SecretKey) :
    OracleComp HashSpec (Bytes 16 × ForsSig) := do
  let (sks, leaves) ← porsGenPairs pos sk (2 ^ (h - 1)) 0 (fun _ => 0#128) (fun _ => 0#128)
  let (root, authList) ← porsFoldLevels pos h 0 (2 ^ (h - 1)) leaves sortedIdxs []
  let skVals : Fin PORS_K → Bytes 16 := fun i => sks (sortedIdxs.getD i.val 0)
  let auth : Fin PORS_MAX_AUTH → Bytes 16 := fun j => authList.getD j.val 0#128
  pure (root, ⟨skVals, auth⟩)

/-- Pure root-only PORS tree evaluation (depends only on `(pos, sk)`, independent of `idxs`). -/
def porsRootPureGen (h : Nat) (pos : BitVec 44) (sk : SecretKey) :
    OracleComp HashSpec (Bytes 16) := do
  let (_, leaves) ← porsGenPairs pos sk (2 ^ (h - 1)) 0 (fun _ => 0#128) (fun _ => 0#128)
  porsFoldLevelsPure pos h 0 (2 ^ (h - 1)) leaves

theorem porsSignGen_fst_eq_pure (h : Nat) (pos : BitVec 44) (sortedIdxs : List Nat)
    (sk : SecretKey) :
    Prod.fst <$> porsSignGen h pos sortedIdxs sk = porsRootPureGen h pos sk := by
  simp only [porsSignGen, porsRootPureGen, map_bind, map_pure]
  refine bind_congr fun p => ?_
  have h1 := porsFoldLevels_fst_eq_pure pos h 0 (2 ^ (h - 1)) p.2 sortedIdxs []
  simpa [map_eq_bind_pure_comp] using h1

/-- Concrete Wave 3 PORS+FP signing (`A = 17`, `327,679` compressions). -/
def forsSign (pos : BitVec 44) (idxs : Fin 9 → BitVec 17) (sk : SecretKey) :
    OracleComp HashSpec (Bytes 16 × ForsSig) :=
  porsSignGen PORS_A pos (porsSorted idxs) sk

/-- Concrete Wave 3 pure PORS root (`A = 17`, depends only on `(pos, sk)`). -/
def forsRootPure (pos : BitVec 44) (sk : SecretKey) : OracleComp HashSpec (Bytes 16) :=
  porsRootPureGen PORS_A pos sk

theorem forsSign_fst_eq_pure (pos : BitVec 44) (idxs : Fin 9 → BitVec 17) (sk : SecretKey) :
    Prod.fst <$> forsSign pos idxs sk = forsRootPure pos sk :=
  porsSignGen_fst_eq_pure PORS_A pos (porsSorted idxs) sk

/-! ### Canonical PORS+FP Octopus verification (`≤ 111` compressions, zero-padding checked) -/

/-- Hash the `PORS_K = 9` leaf secrets in sorted index order (`9` compressions). -/
def porsVerifyLeaves (pos : BitVec 44) (sortedIdxs : List Nat) (skVals : Fin PORS_K → Bytes 16) :
    (rem i : Nat) → OracleComp HashSpec (List (Nat × Bytes 16))
  | 0, _ => pure []
  | rem + 1, i => do
      let idx := sortedIdxs.getD i 0
      let skVal := if hi : i < PORS_K then skVals ⟨i, hi⟩ else 0#128
      let leaf ← hashPorsLeaf pos idx skVal
      let rest ← porsVerifyLeaves pos sortedIdxs skVals rem (i + 1)
      pure ((idx, leaf) :: rest)

/-- One Octopus verification level at Merkle height `height`: combines sibling pairs in `cur`
or consumes the next auth sibling from `auth` at `authIdx`. Returns `(nextCur, nextAuthIdx, hashesUsed)`. -/
def porsVerifyStep (pos : BitVec 44) (height : Nat) (auth : Fin PORS_MAX_AUTH → Bytes 16) :
    List (Nat × Bytes 16) → Nat → OracleComp HashSpec (List (Nat × Bytes 16) × Nat × Nat)
  | [], authIdx => pure ([], authIdx, 0)
  | [(x, vx)], authIdx => do
      let sib := if h : authIdx < PORS_MAX_AUTH then auth ⟨authIdx, h⟩ else 0#128
      let parent ←
        if x % 2 == 0 then hashPorsNode pos height (x / 2) vx sib
        else hashPorsNode pos height (x / 2) sib vx
      pure ([(x / 2, parent)], authIdx + 1, 1)
  | (x, vx) :: (y, vy) :: rest, authIdx =>
      if x % 2 == 0 && y == x + 1 then do
        let parent ← hashPorsNode pos height (x / 2) vx vy
        let (ps, authIdx', c) ← porsVerifyStep pos height auth rest authIdx
        pure ((x / 2, parent) :: ps, authIdx', c + 1)
      else do
        let sib := if h : authIdx < PORS_MAX_AUTH then auth ⟨authIdx, h⟩ else 0#128
        let parent ←
          if x % 2 == 0 then hashPorsNode pos height (x / 2) vx sib
          else hashPorsNode pos height (x / 2) sib vx
        let (ps, authIdx', c) ← porsVerifyStep pos height auth ((y, vy) :: rest) (authIdx + 1)
        pure ((x / 2, parent) :: ps, authIdx', c + 1)

/-- Climb `rem` Octopus levels starting at Merkle height `lvl + 1`. -/
def porsVerifyClimb (pos : BitVec 44) (auth : Fin PORS_MAX_AUTH → Bytes 16) :
    (rem lvl : Nat) → List (Nat × Bytes 16) → Nat →
    OracleComp HashSpec (List (Nat × Bytes 16) × Nat × Nat)
  | 0, _, cur, authIdx => pure (cur, authIdx, 0)
  | rem + 1, lvl, cur, authIdx => do
      let (nextCur, authIdx', c1) ← porsVerifyStep pos (lvl + 1) auth cur authIdx
      let (finalCur, authIdx'', c2) ← porsVerifyClimb pos auth rem (lvl + 1) nextCur authIdx'
      pure (finalCur, authIdx'', c1 + c2)

/-- Zero-padding check for unused PORS auth slots `[authUsed .. PORS_MAX_AUTH)`. -/
def porsAuthPadZero (auth : Fin PORS_MAX_AUTH → Bytes 16) (authUsed : Nat) : Bool :=
  (List.finRange PORS_MAX_AUTH).all fun j =>
    decide (j.val < authUsed) || (auth j == 0#128)

/-- Full PORS+FP verification (`≤ 111` compressions; returns `none` if any unused auth slot is nonzero). -/
def forsVerify (pos : BitVec 44) (idxs : Fin 9 → BitVec 17) (sig : ForsSig) :
    OracleComp HashSpec (Option (Bytes 16) × Nat) := do
  let sorted := porsSorted idxs
  let leaves ← porsVerifyLeaves pos sorted sig.skVals PORS_K 0
  let (top, authUsed, climbComp) ← porsVerifyClimb pos sig.auth PORS_A 0 leaves 0
  let comp := PORS_K + climbComp
  if porsAuthPadZero sig.auth authUsed then
    match top with
    | [(_, root)] => pure (some root, comp)
    | _ => pure (none, comp)
  else
    pure (none, comp)

/-! ### Exact compression bound (`≤ 111`) for `forsVerify` on any valid `porsIdxGood` -/

theorem eval_porsVerifyStep_shape (H : Hash) (pos : BitVec 44) (height : Nat)
    (auth : Fin PORS_MAX_AUTH → Bytes 16) :
    ∀ (cur : List (Nat × Bytes 16)) (authIdx : Nat),
      let r := evalWithAnswerFn H (porsVerifyStep pos height auth cur authIdx)
      r.1.map Prod.fst = (octStep (cur.map Prod.fst)).1 ∧
      r.2.1 = authIdx + (octStep (cur.map Prod.fst)).2.length ∧
      r.2.2 = (octStep (cur.map Prod.fst)).1.length
  | [], authIdx => by simp [porsVerifyStep, octStep]
  | [(x, vx)], authIdx => by
      simp only [porsVerifyStep, List.map_cons, List.map_nil, octStep, evalWithAnswerFn_bind,
        evalWithAnswerFn_pure, List.length_singleton]
      by_cases h : (x % 2 == 0) = true <;> simp [h]
  | (x, vx) :: (y, vy) :: rest, authIdx => by
      simp only [porsVerifyStep, List.map_cons, octStep]
      by_cases hpair : (x % 2 == 0 && y == x + 1) = true
      · simp only [hpair, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.map_cons]
        have ih := eval_porsVerifyStep_shape H pos height auth rest authIdx
        dsimp only at ih
        refine ⟨congrArg (x / 2 :: ·) ih.1, ih.2.1, ?_⟩
        rw [List.length_cons, ih.2.2]
      · simp only [hpair, Bool.false_eq_true, ↓reduceIte]
        have ih := eval_porsVerifyStep_shape H pos height auth ((y, vy) :: rest) (authIdx + 1)
        simp only [List.map_cons] at ih
        by_cases hev : (x % 2 == 0) = true
        · simp only [hev, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.map_cons]
          refine ⟨congrArg (x / 2 :: ·) ih.1, ?_, ?_⟩
          · rw [ih.2.1, List.length_cons]; omega
          · rw [List.length_cons, ih.2.2]
        · simp only [hev, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.map_cons]
          refine ⟨congrArg (x / 2 :: ·) ih.1, ?_, ?_⟩
          · rw [ih.2.1, List.length_cons]; omega
          · rw [List.length_cons, ih.2.2]

theorem eval_porsVerifyClimb_shape (H : Hash) (pos : BitVec 44)
    (auth : Fin PORS_MAX_AUTH → Bytes 16) (rem : Nat) :
    ∀ (lvl : Nat) (cur : List (Nat × Bytes 16)) (authIdx : Nat),
      let r := evalWithAnswerFn H (porsVerifyClimb pos auth rem lvl cur authIdx)
      r.1.map Prod.fst = Nat.iterate (fun u => (octStep u).1) rem (cur.map Prod.fst) ∧
      r.2.1 = authIdx + octAuthCount rem (cur.map Prod.fst) ∧
      r.2.2 + r.1.length = cur.length + octAuthCount rem (cur.map Prod.fst) := by
  induction rem with
  | zero =>
      intro lvl cur authIdx
      simp [porsVerifyClimb, octAuthCount, octAuthCoords]
  | succ rem ih =>
      intro lvl cur authIdx
      simp only [porsVerifyClimb, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      have hs := eval_porsVerifyStep_shape H pos (lvl + 1) auth cur authIdx
      dsimp only at hs
      set stepRes := evalWithAnswerFn H (porsVerifyStep pos (lvl + 1) auth cur authIdx)
      have hc := ih (lvl + 1) stepRes.1 stepRes.2.1
      dsimp only at hc
      have hbal := octStep_balance (cur.map Prod.fst)
      have hlen_cur : (cur.map Prod.fst).length = cur.length := List.length_map _
      have hlen_step : stepRes.1.length = (octStep (cur.map Prod.fst)).1.length := by
        rw [← List.length_map Prod.fst, hs.1]
      refine ⟨?_, ?_, ?_⟩
      · rw [hc.1, hs.1, Function.iterate_succ_apply]
      · rw [hc.2.1, hs.2.1, hs.1, octAuthCount_succ]; omega
      · have hoct := octAuthCount_succ rem (cur.map Prod.fst)
        have h1 : stepRes.2.2 = (octStep (cur.map Prod.fst)).1.length := hs.2.2
        have h2 : (evalWithAnswerFn H (porsVerifyClimb pos auth rem (lvl + 1) stepRes.1 stepRes.2.1)).2.2 +
            (evalWithAnswerFn H (porsVerifyClimb pos auth rem (lvl + 1) stepRes.1 stepRes.2.1)).1.length =
            stepRes.1.length + octAuthCount rem (octStep (cur.map Prod.fst)).1 := by
          rw [← hs.1]; exact hc.2.2
        change stepRes.2.2 +
            (evalWithAnswerFn H (porsVerifyClimb pos auth rem (lvl + 1) stepRes.1 stepRes.2.1)).2.2 +
            (evalWithAnswerFn H (porsVerifyClimb pos auth rem (lvl + 1) stepRes.1 stepRes.2.1)).1.length =
          cur.length + octAuthCount (rem + 1) (cur.map Prod.fst)
        omega

theorem eval_porsVerifyLeaves_fst (H : Hash) (pos : BitVec 44) (sortedIdxs : List Nat)
    (skVals : Fin PORS_K → Bytes 16) (rem : Nat) :
    ∀ (i : Nat), i + rem ≤ sortedIdxs.length →
      (evalWithAnswerFn H (porsVerifyLeaves pos sortedIdxs skVals rem i)).map Prod.fst =
        (sortedIdxs.drop i).take rem := by
  induction rem with
  | zero => intro i _; simp [porsVerifyLeaves]
  | succ rem ih =>
      intro i hi
      simp only [porsVerifyLeaves, evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.map_cons]
      have hget : sortedIdxs.getD i 0 = sortedIdxs[i]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show i < sortedIdxs.length by omega]
      rw [ih (i + 1) (by omega), hget]
      have hdrop : sortedIdxs.drop i = sortedIdxs[i]'(by omega) :: sortedIdxs.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop, List.take_succ_cons]

theorem eval_forsVerify_compressions_le (H : Hash) (pos : BitVec 44)
    (idxs : Fin 9 → BitVec 17) (sig : ForsSig) (hgood : porsIdxGood idxs = true) :
    (evalWithAnswerFn H (forsVerify pos idxs sig)).2 ≤ PORS_VERIFY_MAX_COMPRESSIONS := by
  have ⟨hinj, hoct⟩ := (porsIdxGood_iff idxs).mp hgood
  have hlf : (evalWithAnswerFn H (porsVerifyLeaves pos (porsSorted idxs) sig.skVals PORS_K 0)).map Prod.fst =
      porsSorted idxs := by
    have h1 := eval_porsVerifyLeaves_fst H pos (porsSorted idxs) sig.skVals PORS_K 0
      (by rw [porsSorted_length]; decide)
    rw [List.drop_zero, List.take_of_length_le (by rw [porsSorted_length]; decide)] at h1
    exact h1
  have hlen : (evalWithAnswerFn H (porsVerifyLeaves pos (porsSorted idxs) sig.skVals PORS_K 0)).length = 9 := by
    rw [← List.length_map Prod.fst, hlf, porsSorted_length]
  have hc := eval_porsVerifyClimb_shape H pos sig.auth PORS_A 0
    (evalWithAnswerFn H (porsVerifyLeaves pos (porsSorted idxs) sig.skVals PORS_K 0)) 0
  dsimp only at hc
  rw [hlf] at hc
  have htop_len :
      (evalWithAnswerFn H (porsVerifyClimb pos sig.auth PORS_A 0
        (evalWithAnswerFn H (porsVerifyLeaves pos (porsSorted idxs) sig.skVals PORS_K 0)) 0)).1.length = 1 := by
    have hp := (strictSorted_iff_pairwise_lt _).mp ((strictSorted_porsSorted_iff_inj idxs).mpr hinj)
    have hne : porsSorted idxs ≠ [] := by intro h; have := porsSorted_length idxs; simp [h] at this
    have hit := iter_octStep_singleton_zero PORS_A (porsSorted idxs) hp hne
      (fun _ hx => porsSorted_lt idxs hx)
    rw [← List.length_map Prod.fst, hc.1, hit]; rfl
  have hcomp_le : PORS_K +
      (evalWithAnswerFn H (porsVerifyClimb pos sig.auth PORS_A 0
        (evalWithAnswerFn H (porsVerifyLeaves pos (porsSorted idxs) sig.skVals PORS_K 0)) 0)).2.2 ≤
      PORS_VERIFY_MAX_COMPRESSIONS := by
    have hmax : PORS_VERIFY_MAX_COMPRESSIONS = 111 := rfl
    have hk : PORS_K = 9 := rfl
    have hm : PORS_MAX_AUTH = 94 := rfl
    omega
  unfold forsVerify
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind]
  generalize evalWithAnswerFn H (porsVerifyClimb pos sig.auth PORS_A 0
    (evalWithAnswerFn H (porsVerifyLeaves pos (porsSorted idxs) sig.skVals PORS_K 0)) 0) = climb at hcomp_le ⊢
  rcases climb with ⟨top, authUsed, climbComp⟩
  dsimp only at hcomp_le ⊢
  by_cases hpad : porsAuthPadZero sig.auth authUsed = true
  · rw [if_pos hpad]
    cases top with
    | nil => exact hcomp_le
    | cons a rest =>
        cases rest <;> exact hcomp_le
  · rw [if_neg hpad]
    exact hcomp_le

/-! ### Functional completeness (`forsVerify_honest`) for any fixed `H : Hash` -/

theorem eval_porsGenPairs_spec (H : Hash) (pos : BitVec 44) (sk : SecretKey) (rem : Nat) :
    ∀ (p : Nat) (sks leaves : Nat → Bytes 16),
      let r := evalWithAnswerFn H (porsGenPairs pos sk rem p sks leaves)
      (∀ q, p ≤ q → q < p + rem →
        let pr := evalWithAnswerFn H (hashPrf2Pors pos q sk)
        r.1 (2 * q) = pr.1 ∧ r.1 (2 * q + 1) = pr.2 ∧
        r.2 (2 * q) = evalWithAnswerFn H (hashPorsLeaf pos (2 * q) pr.1) ∧
        r.2 (2 * q + 1) = evalWithAnswerFn H (hashPorsLeaf pos (2 * q + 1) pr.2)) ∧
      (∀ idx, idx < 2 * p ∨ 2 * (p + rem) ≤ idx → r.1 idx = sks idx ∧ r.2 idx = leaves idx) := by
  induction rem with
  | zero =>
      intro p sks leaves
      refine ⟨fun q h1 h2 => by omega, fun idx _ => ⟨rfl, rfl⟩⟩
  | succ rem ih =>
      intro p sks leaves
      simp only [porsGenPairs, evalWithAnswerFn_bind]
      set pr0 := evalWithAnswerFn H (hashPrf2Pors pos p sk)
      set l0 := evalWithAnswerFn H (hashPorsLeaf pos (2 * p) pr0.1)
      set l1 := evalWithAnswerFn H (hashPorsLeaf pos (2 * p + 1) pr0.2)
      set sks' : Nat → Bytes 16 := fun idx =>
        if idx == 2 * p then pr0.1 else if idx == 2 * p + 1 then pr0.2 else sks idx
      set leaves' : Nat → Bytes 16 := fun idx =>
        if idx == 2 * p then l0 else if idx == 2 * p + 1 then l1 else leaves idx
      have ⟨h1, h2⟩ := ih (p + 1) sks' leaves'
      dsimp only at h1 h2 ⊢
      refine ⟨fun q hlo hhi => ?_, fun idx hout => ?_⟩
      · by_cases hqp : q = p
        · subst hqp
          have he0 := h2 (2 * q) (Or.inl (by omega))
          have he1 := h2 (2 * q + 1) (Or.inl (by omega))
          simp only [sks', leaves', beq_self_eq_true, ↓reduceIte,
            show (2 * q + 1 == 2 * q) = false by simp] at he0 he1
          exact ⟨he0.1, he1.1, he0.2, he1.2⟩
        · exact h1 q (by omega) (by omega)
      · have he := h2 idx (by omega)
        simp only [sks', leaves',
          show (idx == 2 * p) = false by simp; omega,
          show (idx == 2 * p + 1) = false by simp; omega, Bool.false_eq_true, ↓reduceIte] at he
        exact he

theorem eval_porsFoldPairs_spec (H : Hash) (pos : BitVec 44) (height : Nat)
    (nodes : Nat → Bytes 16) (rem : Nat) :
    ∀ (j : Nat) (out : Nat → Bytes 16),
      let r := evalWithAnswerFn H (porsFoldPairs pos height nodes rem j out)
      (∀ idx, j ≤ idx → idx < j + rem →
        r idx = evalWithAnswerFn H (hashPorsNode pos height idx (nodes (2 * idx)) (nodes (2 * idx + 1)))) ∧
      (∀ idx, idx < j ∨ j + rem ≤ idx → r idx = out idx) := by
  induction rem with
  | zero => intro j out; exact ⟨fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ rem ih =>
      intro j out
      simp only [porsFoldPairs, evalWithAnswerFn_bind]
      set parent := evalWithAnswerFn H (hashPorsNode pos height j (nodes (2 * j)) (nodes (2 * j + 1)))
      set out' : Nat → Bytes 16 := fun idx => if idx == j then parent else out idx
      have ⟨h1, h2⟩ := ih (j + 1) out'
      refine ⟨fun idx hlo hhi => ?_, fun idx hout => ?_⟩
      · by_cases hj : idx = j
        · subst hj
          have he := h2 idx (Or.inl (by omega))
          simpa [out'] using he
        · exact h1 idx (by omega) (by omega)
      · have he := h2 idx (by omega)
        have hne : idx ≠ j := by omega
        simpa [out', hne] using he

private theorem eval_porsVerifyStep_honest (H : Hash) (pos : BitVec 44) (height width : Nat)
    (nodes nextNodes : Nat → Bytes 16) (auth : Fin PORS_MAX_AUTH → Bytes 16)
    (hnext : ∀ idx < width,
      nextNodes idx = evalWithAnswerFn H (hashPorsNode pos height idx (nodes (2 * idx)) (nodes (2 * idx + 1)))) :
    ∀ (cur : List Nat) (authIdx : Nat),
      (∀ x ∈ cur, x < 2 * width) →
      (∀ i (hi : i < (octStep cur).2.length),
        ∃ hb : authIdx + i < PORS_MAX_AUTH,
          auth ⟨authIdx + i, hb⟩ = nodes ((octStep cur).2[i]'hi)) →
      let r := evalWithAnswerFn H (porsVerifyStep pos height auth (cur.map fun x => (x, nodes x)) authIdx)
      r.1 = (octStep cur).1.map (fun p => (p, nextNodes p)) ∧
      r.2.1 = authIdx + (octStep cur).2.length
  | [], authIdx, _, _ => by simp [porsVerifyStep, octStep]
  | [x], authIdx, hlt, hauth => by
      simp only [List.map_cons, List.map_nil, porsVerifyStep, octStep, List.length_singleton]
      obtain ⟨hb0, h0⟩ := hauth 0 (by simp [octStep])
      simp only [Nat.add_zero, octStep, List.getElem_cons_zero] at hb0 h0
      have hx : x < 2 * width := hlt x List.mem_cons_self
      have hdiv : x / 2 < width := by omega
      rw [dif_pos hb0, h0]
      by_cases hev : x % 2 = 0
      · simp only [hev, beq_self_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        refine ⟨?_, trivial⟩
        simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
        rw [hnext (x / 2) hdiv]
        have h2a : 2 * (x / 2) = x := by omega
        have h2b : x ^^^ 1 = 2 * (x / 2) + 1 := by rw [nat_xor_one_eq, if_pos hev]; omega
        rw [h2b, h2a]
      · simp only [show (x % 2 == 0) = false by simp [hev], Bool.false_eq_true, ↓reduceIte,
          evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        refine ⟨?_, trivial⟩
        simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
        rw [hnext (x / 2) hdiv]
        have h2a : x ^^^ 1 = 2 * (x / 2) := by rw [nat_xor_one_eq, if_neg hev]; omega
        have h2b : 2 * (x / 2) + 1 = x := by omega
        rw [h2a, h2b]
  | x :: y :: tail, authIdx, hlt, hauth => by
      simp only [List.map_cons, porsVerifyStep, octStep]
      cases hpair : (x % 2 == 0 && y == x + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hx : x < 2 * width := hlt x List.mem_cons_self
        have hdiv : x / 2 < width := by omega
        obtain ⟨hb0, h0⟩ := hauth 0 (by simp [octStep, hpair])
        simp only [Nat.add_zero, octStep, hpair, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero] at hb0 h0
        rw [dif_pos hb0, h0]
        have hlt_rest : ∀ z ∈ y :: tail, z < 2 * width := fun z hz =>
          hlt z (List.mem_cons_of_mem _ hz)
        have hauth_rest : ∀ i (hi : i < (octStep (y :: tail)).2.length),
            ∃ hb : (authIdx + 1) + i < PORS_MAX_AUTH,
              auth ⟨(authIdx + 1) + i, hb⟩ = nodes ((octStep (y :: tail)).2[i]'hi) := by
          intro i hi
          obtain ⟨hb, h⟩ := hauth (i + 1) (by simp only [octStep, hpair, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega)
          simp only [octStep, hpair, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ] at h
          have heq : (authIdx + 1) + i = authIdx + (i + 1) := by omega
          refine ⟨by omega, ?_⟩
          convert h using 2
          ext; exact heq
        have ih := eval_porsVerifyStep_honest H pos height width nodes nextNodes auth hnext
          (y :: tail) (authIdx + 1) hlt_rest hauth_rest
        simp only [List.map_cons] at ih
        by_cases hev : x % 2 = 0
        · simp only [hev, beq_self_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          have hp_eq : evalWithAnswerFn H (hashPorsNode pos height (x / 2) (nodes x) (nodes (x ^^^ 1))) =
              nextNodes (x / 2) := by
            rw [hnext (x / 2) hdiv]
            have h2a : 2 * (x / 2) = x := by omega
            have h2b : x ^^^ 1 = 2 * (x / 2) + 1 := by rw [nat_xor_one_eq, if_pos hev]; omega
            rw [h2b, h2a]
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and]
            exact ⟨hp_eq, ih.1⟩
          · rw [ih.2, List.length_cons]; omega
        · simp only [show (x % 2 == 0) = false by simp [hev], Bool.false_eq_true, ↓reduceIte,
            evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          have hp_eq : evalWithAnswerFn H (hashPorsNode pos height (x / 2) (nodes (x ^^^ 1)) (nodes x)) =
              nextNodes (x / 2) := by
            rw [hnext (x / 2) hdiv]
            have h2a : x ^^^ 1 = 2 * (x / 2) := by rw [nat_xor_one_eq, if_neg hev]; omega
            have h2b : 2 * (x / 2) + 1 = x := by omega
            rw [h2a, h2b]
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and]
            exact ⟨hp_eq, ih.1⟩
          · rw [ih.2, List.length_cons]; omega
      · simp only [↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        have hpair' := hpair
        simp only [Bool.and_eq_true, beq_iff_eq] at hpair'
        have hx : x < 2 * width := hlt x List.mem_cons_self
        have hdiv : x / 2 < width := by omega
        have h2a : 2 * (x / 2) = x := by omega
        have h2b : x + 1 = y := by omega
        have hp_eq : evalWithAnswerFn H (hashPorsNode pos height (x / 2) (nodes x) (nodes y)) =
            nextNodes (x / 2) := by
          rw [hnext (x / 2) hdiv, h2a, h2b]
        have hlt_tail : ∀ z ∈ tail, z < 2 * width := fun z hz =>
          hlt z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
        have hauth_tail : ∀ i (hi : i < (octStep tail).2.length),
            ∃ hb : authIdx + i < PORS_MAX_AUTH,
              auth ⟨authIdx + i, hb⟩ = nodes ((octStep tail).2[i]'hi) := by
          intro i hi
          obtain ⟨hb, h⟩ := hauth i (by simp only [octStep, hpair, ↓reduceIte]; exact hi)
          exact ⟨hb, by simpa only [octStep, hpair, ↓reduceIte] using h⟩
        have ih := eval_porsVerifyStep_honest H pos height width nodes nextNodes auth hnext
          tail authIdx hlt_tail hauth_tail
        dsimp only at ih
        refine ⟨?_, ih.2⟩
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and]
        exact ⟨hp_eq, ih.1⟩

private theorem eval_porsFoldLevels_auth_prefix (H : Hash) (pos : BitVec 44) (rem : Nat) :
    ∀ (lvl width : Nat) (nodes : Nat → Bytes 16) (cur : List Nat) (authAcc : List (Bytes 16)),
      ∃ suffix : List (Bytes 16),
        (evalWithAnswerFn H (porsFoldLevels pos rem lvl width nodes cur authAcc)).2 = authAcc ++ suffix ∧
        suffix.length = octAuthCount rem cur := by
  induction rem with
  | zero =>
      intro lvl width nodes cur authAcc
      exact ⟨[], by simp [porsFoldLevels, octAuthCount, octAuthCoords]⟩
  | succ rem ih =>
      intro lvl width nodes cur authAcc
      simp only [porsFoldLevels, evalWithAnswerFn_bind]
      set nextNodes := evalWithAnswerFn H (porsFoldPairs pos (lvl + 1) nodes width 0 (fun _ => 0#128))
      obtain ⟨suf, hsuf, hlen⟩ :=
        ih (lvl + 1) (width / 2) nextNodes (octStep cur).1 (authAcc ++ (octStep cur).2.map nodes)
      refine ⟨(octStep cur).2.map nodes ++ suf, ?_, ?_⟩
      · rw [hsuf, List.append_assoc]
      · simp [hlen, octAuthCount_succ]

private theorem eval_porsFoldLevels_honest (H : Hash) (pos : BitVec 44) (rem : Nat) :
    ∀ (lvl width : Nat) (nodes : Nat → Bytes 16) (cur : List Nat) (authAcc : List (Bytes 16))
      (auth : Fin PORS_MAX_AUTH → Bytes 16),
      (rem = 0 ∨ width = 2 ^ (rem - 1)) →
      cur.Pairwise (· < ·) →
      cur ≠ [] →
      (∀ x ∈ cur, x < 2 ^ rem) →
      authAcc.length + octAuthCount rem cur ≤ PORS_MAX_AUTH →
      (∀ i (hi : i < (evalWithAnswerFn H (porsFoldLevels pos rem lvl width nodes cur authAcc)).2.length),
        authAcc.length ≤ i → ∀ (hb : i < PORS_MAX_AUTH),
        auth ⟨i, hb⟩ = (evalWithAnswerFn H (porsFoldLevels pos rem lvl width nodes cur authAcc)).2[i]'hi) →
      let res := evalWithAnswerFn H (porsFoldLevels pos rem lvl width nodes cur authAcc)
      let vr := evalWithAnswerFn H
        (porsVerifyClimb pos auth rem lvl (cur.map fun x => (x, nodes x)) authAcc.length)
      vr.1 = [(0, res.1)] ∧ vr.2.1 = authAcc.length + octAuthCount rem cur := by
  induction rem with
  | zero =>
      intro lvl width nodes cur authAcc auth _ hpair hne hlt _ _
      cases cur with
      | nil => exact absurd rfl hne
      | cons x rest =>
          have hx0 : x = 0 := by have := hlt x List.mem_cons_self; simp at this; omega
          cases rest with
          | nil =>
              subst hx0
              simp [porsFoldLevels, porsVerifyClimb, octAuthCount, octAuthCoords]
          | cons y _ =>
              have hxy : x < y := (List.pairwise_cons.mp hpair).1 y List.mem_cons_self
              have hy0 : y < 1 := by simpa using hlt y (List.mem_cons_of_mem _ List.mem_cons_self)
              omega
  | succ rem ih =>
      intro lvl width nodes cur authAcc auth hwidth hpair hne hlt hbound hauth
      have hw : width = 2 ^ rem := by
        rcases hwidth with h0 | hw
        · exact absurd h0 (Nat.succ_ne_zero _)
        · simpa using hw
      have h2w : 2 * width = 2 ^ (rem + 1) := by rw [hw, Nat.pow_succ]; omega
      simp only [porsFoldLevels, porsVerifyClimb, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hauth ⊢
      set nextNodes := evalWithAnswerFn H (porsFoldPairs pos (lvl + 1) nodes width 0 (fun _ => 0#128))
      set authAcc' := authAcc ++ (octStep cur).2.map nodes
      obtain ⟨suf, hsuf, hslen⟩ :=
        eval_porsFoldLevels_auth_prefix H pos rem (lvl + 1) (width / 2) nextNodes (octStep cur).1 authAcc'
      have hnext : ∀ idx < width,
          nextNodes idx = evalWithAnswerFn H (hashPorsNode pos (lvl + 1) idx (nodes (2 * idx)) (nodes (2 * idx + 1))) := by
        intro idx hidx
        have hfp := (eval_porsFoldPairs_spec H pos (lvl + 1) nodes width 0 (fun _ => 0#128)).1 idx (Nat.zero_le _) (by omega)
        exact hfp
      have hstep_auth : ∀ i (hi : i < (octStep cur).2.length),
          ∃ hb : authAcc.length + i < PORS_MAX_AUTH,
            auth ⟨authAcc.length + i, hb⟩ = nodes ((octStep cur).2[i]'hi) := by
        intro i hi
        have htot : authAcc.length + (octStep cur).2.length ≤ PORS_MAX_AUTH := by
          rw [octAuthCount_succ] at hbound; omega
        have hi_lt_res : authAcc.length + i <
            (evalWithAnswerFn H (porsFoldLevels pos rem (lvl + 1) (width / 2) nextNodes (octStep cur).1 authAcc')).2.length := by
          rw [hsuf]; simp [authAcc']; omega
        have ha := hauth (authAcc.length + i) hi_lt_res (Nat.le_add_right _ _) (by omega)
        refine ⟨by omega, ?_⟩
        rw [ha]
        have heq : (evalWithAnswerFn H (porsFoldLevels pos rem (lvl + 1) (width / 2) nextNodes (octStep cur).1 authAcc')).2[authAcc.length + i]'hi_lt_res =
            nodes ((octStep cur).2[i]'hi) := by
          simp only [hsuf, authAcc', List.append_assoc]
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          have hsub : authAcc.length + i - authAcc.length = i := Nat.add_sub_cancel_left _ _
          simp only [hsub]
          rw [List.getElem_append_left (by simp [hi])]
          simp
        exact heq
      have hstep := eval_porsVerifyStep_honest H pos (lvl + 1) width nodes nextNodes auth hnext
        cur authAcc.length (fun x hx => by rw [h2w]; exact hlt x hx) hstep_auth
      dsimp only at hstep
      have hwidth' : rem = 0 ∨ width / 2 = 2 ^ (rem - 1) := by
        cases rem with
        | zero => exact Or.inl rfl
        | succ r =>
            right
            rw [hw, Nat.pow_succ]
            simp
      have hpair' : (octStep cur).1.Pairwise (· < ·) := octStep_strictSorted hpair
      have hne' : (octStep cur).1 ≠ [] := octStep_nonempty hne
      have hlt' : ∀ x ∈ (octStep cur).1, x < 2 ^ rem := by
        intro x hx
        obtain ⟨z, hz, rfl⟩ := octStep_fst_mem_div hx
        have := hlt z hz
        rw [Nat.pow_succ] at this
        omega
      have hbound' : authAcc'.length + octAuthCount rem (octStep cur).1 ≤ PORS_MAX_AUTH := by
        simp only [authAcc', List.length_append, List.length_map]
        rw [octAuthCount_succ] at hbound
        omega
      have hauth' : ∀ i (hi : i < (evalWithAnswerFn H (porsFoldLevels pos rem (lvl + 1) (width / 2) nextNodes (octStep cur).1 authAcc')).2.length),
          authAcc'.length ≤ i → ∀ (hb : i < PORS_MAX_AUTH),
          auth ⟨i, hb⟩ = (evalWithAnswerFn H (porsFoldLevels pos rem (lvl + 1) (width / 2) nextNodes (octStep cur).1 authAcc')).2[i]'hi := by
        intro i hi hge hb
        have hge0 : authAcc.length ≤ i := by
          simp only [authAcc', List.length_append] at hge; omega
        exact hauth i hi hge0 hb
      have hih := ih (lvl + 1) (width / 2) nextNodes (octStep cur).1 authAcc' auth
        hwidth' hpair' hne' hlt' hbound' hauth'
      dsimp only at hih
      rw [hstep.1, hstep.2]
      have hlen_acc' : authAcc'.length = authAcc.length + (octStep cur).2.length := by
        simp [authAcc']
      rw [← hlen_acc']
      refine ⟨hih.1, ?_⟩
      rw [hih.2, hlen_acc', octAuthCount_succ]
      omega

private theorem eval_porsVerifyLeaves_honest (H : Hash) (pos : BitVec 44)
    (sortedIdxs : List Nat) (sks leaves : Nat → Bytes 16)
    (hleaf : ∀ x ∈ sortedIdxs, leaves x = evalWithAnswerFn H (hashPorsLeaf pos x (sks x)))
    (hlen : sortedIdxs.length = PORS_K) (rem : Nat) :
    ∀ (i : Nat), i + rem = PORS_K →
      evalWithAnswerFn H (porsVerifyLeaves pos sortedIdxs (fun j : Fin PORS_K => sks (sortedIdxs.getD j.val 0)) rem i) =
        (sortedIdxs.drop i).map (fun x => (x, leaves x)) := by
  induction rem with
  | zero =>
      intro i hi
      have : i = sortedIdxs.length := by omega
      simp [porsVerifyLeaves, this]
  | succ rem ih =>
      intro i hi
      simp only [porsVerifyLeaves, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      have hilt : i < PORS_K := by omega
      rw [dif_pos hilt]
      have hget : sortedIdxs.getD i 0 = sortedIdxs[i]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show i < sortedIdxs.length by omega]
      have hmem : sortedIdxs[i]'(by omega) ∈ sortedIdxs := List.getElem_mem _
      have hhl : evalWithAnswerFn H (hashPorsLeaf pos (sortedIdxs.getD i 0) (sks (sortedIdxs.getD i 0))) =
          leaves (sortedIdxs[i]'(by omega)) := by
        rw [hget, ← hleaf _ hmem]
      rw [hhl, hget, ih (i + 1) (by omega)]
      have hdrop : sortedIdxs.drop i = sortedIdxs[i]'(by omega) :: sortedIdxs.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop, List.map_cons]

private theorem porsVerify_honest_gen (H : Hash) (h : Nat) (hh : 1 ≤ h) (pos : BitVec 44)
    (sortedIdxs : List Nat) (sk : SecretKey)
    (hpair : sortedIdxs.Pairwise (· < ·))
    (hlen : sortedIdxs.length = PORS_K)
    (hlt : ∀ x ∈ sortedIdxs, x < 2 ^ h)
    (hoct : octAuthCount h sortedIdxs ≤ PORS_MAX_AUTH) :
    let s := evalWithAnswerFn H (porsSignGen h pos sortedIdxs sk)
    let leaves := evalWithAnswerFn H (porsVerifyLeaves pos sortedIdxs s.2.skVals PORS_K 0)
    let vr := evalWithAnswerFn H (porsVerifyClimb pos s.2.auth h 0 leaves 0)
    vr.1 = [(0, s.1)] ∧ porsAuthPadZero s.2.auth vr.2.1 = true := by
  have hne : sortedIdxs ≠ [] := by
    intro hnil; simp [hnil, PORS_K] at hlen
  simp only [porsSignGen, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  set gp := evalWithAnswerFn H (porsGenPairs pos sk (2 ^ (h - 1)) 0 (fun _ => 0#128) (fun _ => 0#128))
  set fl := evalWithAnswerFn H (porsFoldLevels pos h 0 (2 ^ (h - 1)) gp.2 sortedIdxs [])
  have hleaf : ∀ x ∈ sortedIdxs, gp.2 x = evalWithAnswerFn H (hashPorsLeaf pos x (gp.1 x)) := by
    intro x hx
    have hxlt : x < 2 ^ h := hlt x hx
    have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
      cases h with
      | zero => omega
      | succ h' => simp [Nat.pow_succ, Nat.mul_comm]
    have hq : x / 2 < 2 ^ (h - 1) := by omega
    have hspec := (eval_porsGenPairs_spec H pos sk (2 ^ (h - 1)) 0 (fun _ => 0#128) (fun _ => 0#128)).1
      (x / 2) (Nat.zero_le _) (by simpa using hq)
    dsimp only at hspec
    by_cases hev : x % 2 = 0
    · have h2 : 2 * (x / 2) = x := by omega
      rw [← h2, hspec.1, hspec.2.2.1]
    · have h2 : 2 * (x / 2) + 1 = x := by omega
      rw [← h2, hspec.2.1, hspec.2.2.2]
  have hvl := eval_porsVerifyLeaves_honest H pos sortedIdxs gp.1 gp.2 hleaf hlen PORS_K 0 rfl
  simp only [List.drop_zero] at hvl
  rw [hvl]
  obtain ⟨suf, hsuf, hslen⟩ :=
    eval_porsFoldLevels_auth_prefix H pos h 0 (2 ^ (h - 1)) gp.2 sortedIdxs []
  have hfl_len : fl.2.length = octAuthCount h sortedIdxs := by
    change (evalWithAnswerFn H (porsFoldLevels pos h 0 (2 ^ (h - 1)) gp.2 sortedIdxs [])).2.length = _
    rw [hsuf, List.nil_append, hslen]
  have hfold := eval_porsFoldLevels_honest H pos h 0 (2 ^ (h - 1)) gp.2 sortedIdxs []
    (fun j : Fin PORS_MAX_AUTH => fl.2.getD j.val 0#128)
    (Or.inr rfl) hpair hne hlt (by simpa using hoct)
    (fun i hi _ _ => by
      change fl.2.getD i 0#128 = fl.2[i]'hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl)
  dsimp only at hfold
  simp only [List.length_nil] at hfold
  refine ⟨hfold.1, ?_⟩
  rw [hfold.2]
  unfold porsAuthPadZero
  rw [List.all_eq_true]
  intro j _
  by_cases hj : j.val < 0 + octAuthCount h sortedIdxs
  · simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl hj
  · have hge : fl.2.length ≤ j.val := by omega
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact Or.inr (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl)

/-- **PORS+FP functional completeness:** for any fixed oracle `H`, valid `idxs` (`porsIdxGood`),
`forsVerify` on the signature produced by `forsSign` recovers the exact `forsSign` root (and passes
the zero-padding check on unused auth slots). -/
theorem forsVerify_honest (H : Hash) (pos : BitVec 44) (idxs : Fin 9 → BitVec 17)
    (sk : SecretKey) (hgood : porsIdxGood idxs = true) :
    (evalWithAnswerFn H (forsVerify pos idxs (evalWithAnswerFn H (forsSign pos idxs sk)).2)).1 =
      some (evalWithAnswerFn H (forsSign pos idxs sk)).1 := by
  have ⟨hinj, hoct⟩ := (porsIdxGood_iff idxs).mp hgood
  have hpair : (porsSorted idxs).Pairwise (· < ·) :=
    (strictSorted_iff_pairwise_lt _).mp ((strictSorted_porsSorted_iff_inj idxs).mpr hinj)
  have hlt : ∀ x ∈ porsSorted idxs, x < 2 ^ PORS_A := fun _ hx => porsSorted_lt idxs hx
  have hgen := porsVerify_honest_gen H PORS_A (by decide) pos (porsSorted idxs) sk
    hpair (porsSorted_length idxs) hlt hoct
  dsimp only at hgen
  unfold forsVerify forsSign
  simp only [evalWithAnswerFn_bind]
  rw [hgen.2, if_pos rfl, hgen.1]
  rfl

end ShrincsGolfCandidate.W2.Spec


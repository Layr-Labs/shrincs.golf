import ShrincsGolfCandidate.W3.Prog.Common

/-!
# Wave 3 Verified Parameter-Invariant Sort and Octopus Count Refinements

Pure machine-level refinements (independent of `W3/Spec` parameters) for:
1. `procSortWords_spec`: proves `procSortWords` executes an in-place unsigned 64-bit
   insertion sort yielding a `List.Perm` that is `List.Pairwise (·.toNat ≤ ·.toNat)`
   (hence uniquely equal to any canonical ascending sort).
2. `procOctCount_spec`: proves `procOctCount` checks strict distinctness of
   `OCT_IDX[0..k) >>> shift` and computes exact `octCountList a idxs` over `a` Octopus levels.
-/

namespace ShrincsGolfCandidate.W3.Ref
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 MachineState
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W3.Asm
open ShrincsGolfCandidate.W3.Prog

/-! ### 1. Pure reference functions and list helpers -/

/-- One bottom-up Octopus level compaction step on a list of node indices.
Returns `(authNodesConsumed, parentIndices)`. -/
def octStepList : List Nat → Nat × List Nat
  | [] => (0, [])
  | [x] => (1, [x / 2])
  | x :: y :: rest =>
    if x % 2 = 0 ∧ y = x + 1 then
      let p := octStepList rest
      (p.1, (x / 2) :: p.2)
    else
      let p := octStepList (y :: rest)
      (p.1 + 1, (x / 2) :: p.2)

/-- Total Octopus auth-node count over `lvl` levels starting from `xs`. -/
def octCountList : Nat → List Nat → Nat
  | 0, _ => 0
  | lvl + 1, xs =>
    let p := octStepList xs
    p.1 + octCountList lvl p.2

theorem octStepList_length_le : ∀ xs : List Nat, (octStepList xs).2.length ≤ xs.length
  | [] => by simp [octStepList]
  | [_] => by simp [octStepList]
  | x :: y :: rest => by
    simp only [octStepList]
    split
    · have ih := octStepList_length_le rest
      simp only [List.length_cons]; omega
    · have ih := octStepList_length_le (y :: rest)
      simp only [List.length_cons] at ih ⊢; omega

theorem octStepList_auth_le : ∀ xs : List Nat, (octStepList xs).1 ≤ xs.length
  | [] => by simp [octStepList]
  | [_] => by simp [octStepList]
  | x :: y :: rest => by
    simp only [octStepList]
    split
    · have ih := octStepList_auth_le rest
      simp only [List.length_cons]; omega
    · have ih := octStepList_auth_le (y :: rest)
      simp only [List.length_cons] at ih ⊢; omega

theorem octCountList_le (lvl : Nat) : ∀ xs : List Nat, octCountList lvl xs ≤ lvl * xs.length := by
  induction lvl with
  | zero => intro xs; simp [octCountList]
  | succ l ih =>
    intro xs
    simp only [octCountList]
    have h1 := octStepList_auth_le xs
    have h2 := octStepList_length_le xs
    have h3 := ih (octStepList xs).2
    have h4 : l * (octStepList xs).2.length ≤ l * xs.length := Nat.mul_le_mul_left l h2
    have h5 : (l + 1) * xs.length = xs.length + l * xs.length := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

theorem octStepList_lt_bound (B : Nat) :
    ∀ xs : List Nat, (∀ x ∈ xs, x < B) → ∀ y ∈ (octStepList xs).2, y < B
  | [], _, _, hy => by simp [octStepList] at hy
  | [x], hxs, y, hy => by
    simp only [octStepList, List.mem_singleton] at hy
    subst hy
    have hx := hxs x (by simp)
    omega
  | x :: y :: rest, hxs, z, hz => by
    simp only [octStepList] at hz
    split at hz
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · have hx := hxs x (by simp); omega
      · exact octStepList_lt_bound B rest (fun u hu => hxs u (by simp [hu])) z hz
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · have hx := hxs x (by simp); omega
      · exact octStepList_lt_bound B (y :: rest) (fun u hu => hxs u (by simp [hu])) z hz

/-- Read `n` consecutive 64-bit words starting at `base`. -/
def readArr (s : MachineState) (base : Word) (n : Nat) : List Word :=
  (List.range n).map fun j => s.getMem (base + BitVec.ofNat 64 (8 * j))

theorem readArr_length (s : MachineState) (base : Word) (n : Nat) :
    (readArr s base n).length = n := by
  simp [readArr]

theorem readArr_getElem (s : MachineState) (base : Word) (n i : Nat) (hi : i < n) :
    (readArr s base n)[i]'(by simp [readArr, hi]) = s.getMem (base + BitVec.ofNat 64 (8 * i)) := by
  simp [readArr]

/-- Uniqueness of ascending-sorted `List Word` permutation. -/
theorem list_word_sorted_perm_unique :
    ∀ {xs ys : List Word},
      xs.Perm ys →
      xs.Pairwise (fun u v => u.toNat ≤ v.toNat) →
      ys.Pairwise (fun u v => u.toNat ≤ v.toNat) →
      xs = ys := by
  intro xs ys hperm hxs hys
  exact hperm.eq_of_pairwise (fun a _ b _ hab hba => BitVec.eq_of_toNat_eq (Nat.le_antisymm hab hba)) hxs hys

/-! ### 2. Sign-extension & arithmetic micro-lemmas for `procSortWords` and `procOctCount` -/

private theorem se12_neg8  : signExtend12 0xFF8#12 = (-8#64) := by decide
private theorem se12_2047  : signExtend12 0x7FF#12 = 2047#64 := by decide
private theorem se12_520   : signExtend12 0x520#12 = 0x520#64 := by decide
private theorem se12_528   : signExtend12 0x528#12 = 0x528#64 := by decide
private theorem se12_200   : signExtend12 0x200#12 = 0x200#64 := by decide
private theorem se13_16    : signExtend13 16#13 = 16#64 := by decide
private theorem se13_24    : signExtend13 24#13 = 24#64 := by decide
private theorem se13_32    : signExtend13 32#13 = 32#64 := by decide
private theorem se13_40    : signExtend13 40#13 = 40#64 := by decide
private theorem se13_72    : signExtend13 72#13 = 72#64 := by decide
private theorem se13_84    : signExtend13 84#13 = 84#64 := by decide
private theorem se13_108   : signExtend13 108#13 = 108#64 := by decide
private theorem se13_144   : signExtend13 144#13 = 144#64 := by decide
private theorem se21_8     : signExtend21 8#21 = 8#64 := by decide
private theorem se21_neg28 : signExtend21 0x1FFFE4#21 = (-28#64) := by decide
private theorem se21_neg36 : signExtend21 0x1FFFDC#21 = (-36#64) := by decide
private theorem se21_neg68 : signExtend21 0x1FFFBC#21 = (-68#64) := by decide
private theorem se21_neg80 : signExtend21 0x1FFFB0#21 = (-80#64) := by decide
private theorem se21_neg104 : signExtend21 0x1FFF98#21 = (-104#64) := by decide

private theorem word_shl3 (k : Nat) (hk : 8 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k) <<< (3#6 : BitVec 6).toNat = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, show (3#6 : BitVec 6).toNat = 3 by decide,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : k * 2 ^ 3 < 2 ^ 64), Nat.mod_eq_of_lt hk]
  omega

private theorem arr_slot_toNat {arr : Word} {n j : Nat}
    (hrng : arr.toNat + 8 * n ≤ MEMORY_BYTES) (hj : j < n) :
    (arr + BitVec.ofNat 64 (8 * j)).toNat = arr.toNat + 8 * j := by
  have hlt : arr.toNat + 8 * j < 2 ^ 64 := by unfold MEMORY_BYTES at hrng; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * j < 2 ^ 64), Nat.mod_eq_of_lt hlt]

private theorem arr_slot_sub8 {arr : Word} {j : Nat} (hj : 1 ≤ j) :
    (arr + BitVec.ofNat 64 (8 * j)) + (-8#64) = arr + BitVec.ofNat 64 (8 * (j - 1)) := by
  have h1 : BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (8 * (j - 1)) + 8#64 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  rw [h1, ← BitVec.add_assoc, add_sub_self_word]

private theorem arr_slot_ne {arr : Word} {n j k : Nat}
    (hrng : arr.toNat + 8 * n ≤ MEMORY_BYTES) (hj : j < n) (hk : k < n) (hne : j ≠ k) :
    arr + BitVec.ofNat 64 (8 * j) ≠ arr + BitVec.ofNat 64 (8 * k) := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  rw [arr_slot_toNat hrng hj, arr_slot_toNat hrng hk] at ht
  omega

private theorem arr_slot_accessValid {arr : Word} {n j : Nat}
    (hal : arr.toNat % 8 = 0) (hrng : arr.toNat + 8 * n ≤ MEMORY_BYTES) (hj : j < n) :
    accessValid (arr + BitVec.ofNat 64 (8 * j)) 8 = true := by
  unfold accessValid rangeValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, arr_slot_toNat hrng hj]
  exact ⟨by omega, by omega⟩

private theorem readArr_setMem_eq {s : MachineState} {arr : Word} {n idx : Nat} {v : Word}
    (hrng : arr.toNat + 8 * n ≤ MEMORY_BYTES) (hidx : idx < n) :
    readArr (s.setMem (arr + BitVec.ofNat 64 (8 * idx)) v) arr n =
      (readArr s arr n).set idx v := by
  apply List.ext_getElem (by simp [readArr])
  intro j h1 h2
  simp only [readArr, List.getElem_map, List.getElem_range, List.getElem_set]
  by_cases hje : idx = j
  · subst hje; simp only [ite_true, getMem_setMem_eq]
  · simp only [hje, ite_false]
    exact getMem_setMem_ne (arr_slot_ne hrng (by simp [readArr] at h1; omega) hidx (Ne.symm hje))

private theorem setReg_setReg_same (s : MachineState) (r : Reg) (v1 v2 : Word) :
    (s.setReg r v1).setReg r v2 = s.setReg r v2 := by
  cases r
  · rfl
  all_goals
    dsimp only [setReg]; congr 1; funext r'
    split <;> simp_all

/-! ### 3. `procSortWords` refinement (in-place insertion sort on `a1` words at `a0`) -/

/-- Pure insertion of `key` into sorted prefix `xs` (length `i`), matching the inner loop of `procSortWords`. -/
def insertSorted (key : Word) : List Word → List Word
  | [] => [key]
  | x :: xs => if x.toNat ≤ key.toNat then x :: insertSorted key xs else key :: x :: xs

/-- Pure insertion sort on `List Word` (matching `procSortWords`). -/
def insertionSortWords : List Word → List Word
  | [] => []
  | x :: xs => insertSorted x (insertionSortWords xs)

private theorem insertSorted_perm (key : Word) : ∀ xs : List Word, (insertSorted key xs).Perm (key :: xs)
  | [] => List.Perm.refl _
  | x :: xs => by
    simp only [insertSorted]
    split
    · exact ((insertSorted_perm key xs).cons x).trans (List.Perm.swap key x xs)
    · exact List.Perm.refl _

private theorem insertSorted_pairwise (key : Word) :
    ∀ {xs : List Word}, xs.Pairwise (fun u v => u.toNat ≤ v.toNat) →
      (insertSorted key xs).Pairwise (fun u v => u.toNat ≤ v.toNat)
  | [], _ => by simp [insertSorted]
  | x :: xs, h => by
    rw [List.pairwise_cons] at h
    simp only [insertSorted]
    split
    · rename_i hle
      rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, insertSorted_pairwise key h.2⟩
      have hmem := (insertSorted_perm key xs).subset hy
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact hle
      · exact h.1 y hmem
    · rename_i hgt
      rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, List.pairwise_cons.mpr h⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · have := h.1 y hy; omega

/-- Inner loop of `procSortWords` starting at `pc = base + 24`, `t2 = key`, `t3 = j`.
Given that `s` holds `pref = xs[0..j)` at `[0..j)`, `suf = xs[j..i)` (all `> key`) shifted into
`[j+1..i]`, and `s` matches `xs` outside `[0..i]`: the inner loop finishes at `pc = base + 68`
(`i += 1`) with `[0..i]` holding `pref' ++ [key] ++ suf'` which is a sorted `Perm` of `key :: (pref ++ suf)`. -/
private theorem procSortWords_inner {image : Image} {base arr : Word} {n i : Nat}
    (hcode : CodeAt image base procSortWords)
    (hal : arr.toNat % 8 = 0)
    (hrng : arr.toNat + 8 * n ≤ MEMORY_BYTES)
    (hi_lt : i < n) :
    ∀ (j : Nat) (key : Word) (s : MachineState),
      j ≤ i →
      s.pc = base + 24#64 →
      s.getReg a0 = arr →
      s.getReg a1 = BitVec.ofNat 64 n →
      s.getReg t0 = BitVec.ofNat 64 i →
      s.getReg t2 = key →
      s.getReg t3 = BitVec.ofNat 64 j →
      (∀ u v, u < v → v < j →
        (s.getMem (arr + BitVec.ofNat 64 (8 * u))).toNat ≤ (s.getMem (arr + BitVec.ofNat 64 (8 * v))).toNat) →
      (∀ u v, j < u → u < v → v ≤ i →
        (s.getMem (arr + BitVec.ofNat 64 (8 * u))).toNat ≤ (s.getMem (arr + BitVec.ofNat 64 (8 * v))).toNat) →
      (∀ u, j < u → u ≤ i →
        key.toNat < (s.getMem (arr + BitVec.ofNat 64 (8 * u))).toNat) →
      (∀ u v, u < j → j < v → v ≤ i →
        (s.getMem (arr + BitVec.ofNat 64 (8 * u))).toNat ≤ (s.getMem (arr + BitVec.ofNat 64 (8 * v))).toNat) →
      ∃ (c : Nat) (s' : MachineState),
        c ≤ 8 * j + 8 ∧
        Steps image s c c s' ∧
        s'.pc = base + 4#64 ∧
        s'.getReg t0 = BitVec.ofNat 64 (i + 1) ∧
        (∀ r : Reg, r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → s'.getReg r = s.getReg r) ∧
        (∀ wa : Word, (∀ k ≤ i, wa ≠ arr + BitVec.ofNat 64 (8 * k)) → s'.getMem wa = s.getMem wa) ∧
        (∀ u v, u < v → v ≤ i →
          (s'.getMem (arr + BitVec.ofNat 64 (8 * u))).toNat ≤ (s'.getMem (arr + BitVec.ofNat 64 (8 * v))).toNat) ∧
        (readArr s' arr (i + 1)).Perm
          (key :: ((List.range j).map (fun k => s.getMem (arr + BitVec.ofNat 64 (8 * k))) ++
                   (List.range (i - j)).map (fun k => s.getMem (arr + BitVec.ofNat 64 (8 * (j + 1 + k)))))) := by
  intro j
  induction j with
  | zero =>
    intro key s _ hpc ha0 ha1 ht0 ht2 ht3 _ hsortR hkeyR _
    have hf6 : fetch image s = some (.base (.BEQ t3 zero 32#13)) :=
      codeAt_fetch_at hcode (i := 6) (by rfl) (decode_beq t3 zero 32#13 (by decide)) hpc
    have st6 : Steps image s 1 1 (s.setPC (base + 56#64)) :=
      (step_beq_taken hf6 (by rw [ht3, getReg_zero])).of_state_eq (by
        rw [hpc, se13_32, add_word_const])
    have st14 : Steps image (s.setPC (base + 56#64)) 1 1
        ((s.setReg t4 0#64).setPC (base + 60#64)) :=
      (step_slli (codeAt_fetch_at hcode (i := 14) (by rfl) (decode_slli ..) rfl)).of_state_eq (by
        rw [getReg_setPC, ht3, show (0#64 : Word) <<< (3#6 : BitVec 6).toNat = 0#64 by decide,
          pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    have st15 : Steps image ((s.setReg t4 0#64).setPC (base + 60#64)) 1 1
        ((s.setReg t4 arr).setPC (base + 64#64)) :=
      (step_add (codeAt_fetch_at hcode (i := 15) (by rfl) (decode_add ..) rfl)).of_state_eq (by
        simp only [getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), ha0, getReg_setReg_eq (by decide),
          BitVec.add_zero, pc_setPC', setReg_setPC, setReg_setReg_same, setPC_setPC, add_word_const])
    have hacc0 : accessValid (arr + BitVec.ofNat 64 (8 * 0)) 8 = true := arr_slot_accessValid hal hrng (by omega)
    have st16 : Steps image ((s.setReg t4 arr).setPC (base + 64#64)) 1 1
        (((s.setReg t4 arr).setMem arr key).setPC (base + 68#64)) :=
      (Asm.step_sd (codeAt_fetch_at hcode (i := 16) (by rfl) (decode_sd ..) rfl)
        (by rw [getReg_setPC, getReg_setReg_eq (by decide), signExtend12_zero, BitVec.add_zero]; simpa using hacc0)).of_state_eq (by
        simp only [getReg_setPC, signExtend12_zero, BitVec.add_zero, pc_setPC', setMem_setPC, setPC_setPC, add_word_const]
        rw [getReg_setReg_eq (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht2])
    have hi_add1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    have st17 : Steps image (((s.setReg t4 arr).setMem arr key).setPC (base + 68#64)) 1 1
        ((((s.setReg t4 arr).setMem arr key).setReg t0 (BitVec.ofNat 64 (i + 1))).setPC (base + 72#64)) :=
      (step_addi (codeAt_fetch_at hcode (i := 17) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        rw [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide), ht0,
          signExtend12_one, hi_add1, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    set s' := (((s.setReg t4 arr).setMem arr key).setReg t0 (BitVec.ofNat 64 (i + 1))).setPC (base + 4#64)
    have st18 : Steps image
        ((((s.setReg t4 arr).setMem arr key).setReg t0 (BitVec.ofNat 64 (i + 1))).setPC (base + 72#64)) 1 1 s' :=
      (step_jal (codeAt_fetch_at hcode (i := 18) (by rfl) (decode_jal zero 0x1FFFBC#21 (by decide)) rfl)).of_state_eq (by
        rw [setReg_zero, pc_setPC', se21_neg68, setPC_setPC]
        have hpc4 : base + 72#64 + (-68#64) = base + 4#64 := by
          rw [BitVec.add_assoc, show (72#64 : Word) + (-68#64) = 4#64 by decide]
        rw [hpc4])
    have hs'_mem0 : s'.getMem arr = key := by
      simp only [s', getMem_setPC, getMem_setReg, getMem_setMem_eq]
    have hs'_mem_ne : ∀ wa, wa ≠ arr → s'.getMem wa = s.getMem wa := fun wa hne => by
      simp only [s', getMem_setPC, getMem_setReg, getMem_setMem_ne hne]
    refine ⟨6, s', by omega,
      Steps.of_eq (Steps.trans st6 (Steps.trans st14 (Steps.trans st15 (Steps.trans st16 (Steps.trans st17 st18)))))
        (by omega) (by omega),
      rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [s', getReg_setPC]; rw [getReg_setReg_eq (by decide)]
    · intro r hr0 _ _ _ hr4 _
      simp only [s', getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr0), getReg_setMem, getReg_setReg_ne _ _ _ _ (Ne.symm hr4)]
    · intro wa hwa; exact hs'_mem_ne wa (by simpa using hwa 0 (by omega))
    · intro u v huv hv
      cases u with
      | zero =>
        rw [show arr + BitVec.ofNat 64 (8 * 0) = arr by simp, hs'_mem0,
          hs'_mem_ne _ (by simpa using arr_slot_ne hrng (by omega) (by omega) (show v ≠ 0 by omega))]
        exact Nat.le_of_lt (hkeyR v (by omega) hv)
      | succ u' =>
        rw [hs'_mem_ne _ (by simpa using arr_slot_ne hrng (by omega) (by omega) (show u' + 1 ≠ 0 by omega)),
          hs'_mem_ne _ (by simpa using arr_slot_ne hrng (by omega) (by omega) (show v ≠ 0 by omega))]
        exact hsortR (u' + 1) v (by omega) huv hv
    · have hrr : readArr s' arr (i + 1) =
          key :: (List.range i).map (fun k => s.getMem (arr + BitVec.ofNat 64 (8 * (1 + k)))) := by
        apply List.ext_getElem (by simp [readArr])
        intro idx h1 h2
        cases idx with
        | zero => simp [readArr, hs'_mem0]
        | succ m =>
          have hm_lt : m + 1 < i + 1 := by simp only [readArr, List.length_map, List.length_range] at h1; exact h1
          simp only [readArr, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
          rw [hs'_mem_ne _ (by simpa using arr_slot_ne hrng (by omega) (by omega) (show m + 1 ≠ 0 by omega))]
          congr 3; omega
      simp only [List.range_zero, List.map_nil, List.nil_append, Nat.sub_zero, Nat.zero_add, hrr]
      exact List.Perm.refl _
  | succ j' ih =>
    intro key s hj_le hpc ha0 ha1 ht0 ht2 ht3 hsortL hsortR hkeyR hLR
    have hmem_lt : 8 * (j' + 1) < 2 ^ 64 := by unfold MEMORY_BYTES at hrng; omega
    have hj_ne0 : s.getReg t3 ≠ s.getReg zero := by
      rw [ht3, getReg_zero]; intro heq; have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : Word).toNat = 0 by decide] at ht; omega
    have hf6 : fetch image s = some (.base (.BEQ t3 zero 32#13)) :=
      codeAt_fetch_at hcode (i := 6) (by rfl) (decode_beq t3 zero 32#13 (by decide)) hpc
    have st6 : Steps image s 1 1 (s.setPC (base + 28#64)) :=
      (step_beq_not_taken hf6 hj_ne0).of_state_eq (by rw [hpc, add_word_const])
    have st7 : Steps image (s.setPC (base + 28#64)) 1 1
        ((s.setReg t4 (BitVec.ofNat 64 (8 * (j' + 1)))).setPC (base + 32#64)) :=
      (step_slli (codeAt_fetch_at hcode (i := 7) (by rfl) (decode_slli ..) rfl)).of_state_eq (by
        rw [getReg_setPC, ht3, word_shl3 (j' + 1) hmem_lt, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    set slotJ := arr + BitVec.ofNat 64 (8 * (j' + 1))
    set slotP := arr + BitVec.ofNat 64 (8 * j')
    have st8 : Steps image ((s.setReg t4 (BitVec.ofNat 64 (8 * (j' + 1)))).setPC (base + 32#64)) 1 1
        ((s.setReg t4 slotJ).setPC (base + 36#64)) :=
      (step_add (codeAt_fetch_at hcode (i := 8) (by rfl) (decode_add ..) rfl)).of_state_eq (by
        simp only [getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), ha0, getReg_setReg_eq (by decide),
          pc_setPC', setReg_setPC, setReg_setReg_same, setPC_setPC, add_word_const])
    have hsub8 : slotJ + signExtend12 0xFF8#12 = slotP := by
      rw [se12_neg8]; exact arr_slot_sub8 (j := j' + 1) (by omega)
    have haccP : accessValid slotP 8 = true := arr_slot_accessValid hal hrng (by omega)
    set prev := s.getMem slotP
    have st9 : Steps image ((s.setReg t4 slotJ).setPC (base + 36#64)) 1 1
        (((s.setReg t4 slotJ).setReg t5 prev).setPC (base + 40#64)) :=
      (Asm.step_ld (codeAt_fetch_at hcode (i := 9) (by rfl) (decode_ld ..) rfl)
        (by rw [getReg_setPC, getReg_setReg_eq (by decide), hsub8]; exact haccP)).of_state_eq (by
        rw [getReg_setPC, getReg_setReg_eq (by decide), hsub8, getMem_setPC, getMem_setReg,
          pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    set s10 := ((s.setReg t4 slotJ).setReg t5 prev).setPC (base + 40#64)
    have hf10 : fetch image s10 = some (.base (.BGEU t2 t5 16#13)) :=
      codeAt_fetch_at hcode (i := 10) (by rfl) (decode_bgeu t2 t5 16#13 (by decide)) rfl
    have h10_t2 : s10.getReg t2 = key := by
      simp only [s10, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht2]
    have h10_t5 : s10.getReg t5 = prev := by
      simp only [s10, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
    have h4step : Steps image s 4 4 s10 :=
      Steps.of_eq (Steps.trans st6 (Steps.trans st7 (Steps.trans st8 st9))) (by omega) (by omega)
    by_cases hle : prev.toNat ≤ key.toNat
    · -- key >= prev -> branch to store at base + 56
      have hult_f : BitVec.ult (s10.getReg t2) (s10.getReg t5) = false := by
        rw [h10_t2, h10_t5, BitVec.ult_eq_decide]; exact decide_eq_false (by omega)
      have st10 : Steps image s10 1 1 (((s.setReg t4 slotJ).setReg t5 prev).setPC (base + 56#64)) :=
        (step_bgeu_taken hf10 hult_f).of_state_eq (by
          simp only [s10, pc_setPC', se13_16, setPC_setPC, add_word_const])
      have st14 : Steps image (((s.setReg t4 slotJ).setReg t5 prev).setPC (base + 56#64)) 1 1
          ((((s.setReg t4 slotJ).setReg t5 prev).setReg t4 (BitVec.ofNat 64 (8 * (j' + 1)))).setPC (base + 60#64)) :=
        (step_slli (codeAt_fetch_at hcode (i := 14) (by rfl) (decode_slli ..) rfl)).of_state_eq (by
          rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            ht3, word_shl3 (j' + 1) hmem_lt, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      set sr := (((s.setReg t4 slotJ).setReg t5 prev).setReg t4 (BitVec.ofNat 64 (8 * (j' + 1)))).setReg t4 slotJ
      have st15 : Steps image
          ((((s.setReg t4 slotJ).setReg t5 prev).setReg t4 (BitVec.ofNat 64 (8 * (j' + 1)))).setPC (base + 60#64))
          1 1 (sr.setPC (base + 64#64)) :=
        (step_add (codeAt_fetch_at hcode (i := 15) (by rfl) (decode_add ..) rfl)).of_state_eq (by
          simp only [getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), ha0, getReg_setReg_eq (by decide),
            pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have haccJ : accessValid slotJ 8 = true := arr_slot_accessValid hal hrng (by omega)
      have st16 : Steps image (sr.setPC (base + 64#64)) 1 1 ((sr.setMem slotJ key).setPC (base + 68#64)) :=
        (Asm.step_sd (codeAt_fetch_at hcode (i := 16) (by rfl) (decode_sd ..) rfl)
          (by simp only [sr, getReg_setPC, signExtend12_zero, BitVec.add_zero]
              rw [getReg_setReg_eq (by decide)]; exact haccJ)).of_state_eq (by
          simp only [sr, getReg_setPC, signExtend12_zero, BitVec.add_zero, pc_setPC', setMem_setPC, setPC_setPC, add_word_const]
          rw [getReg_setReg_eq (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), ht2])
      have hi_add1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have st17 : Steps image ((sr.setMem slotJ key).setPC (base + 68#64)) 1 1
          (((sr.setMem slotJ key).setReg t0 (BitVec.ofNat 64 (i + 1))).setPC (base + 72#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 17) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
          simp only [sr, getReg_setPC, getReg_setMem, signExtend12_one, pc_setPC', setReg_setPC, setPC_setPC, add_word_const]
          rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht0, hi_add1])
      set s' := ((sr.setMem slotJ key).setReg t0 (BitVec.ofNat 64 (i + 1))).setPC (base + 4#64)
      have st18 : Steps image (((sr.setMem slotJ key).setReg t0 (BitVec.ofNat 64 (i + 1))).setPC (base + 72#64)) 1 1 s' :=
        (step_jal (codeAt_fetch_at hcode (i := 18) (by rfl) (decode_jal zero 0x1FFFBC#21 (by decide)) rfl)).of_state_eq (by
          rw [setReg_zero, pc_setPC', se21_neg68, setPC_setPC]
          have hpc4 : base + 72#64 + (-68#64) = base + 4#64 := by
            rw [BitVec.add_assoc, show (72#64 : Word) + (-68#64) = 4#64 by decide]
          rw [hpc4])
      have hs'_memJ : s'.getMem slotJ = key := by
        simp only [s', getMem_setPC, getMem_setReg, getMem_setMem_eq]
      have hs'_mem_ne : ∀ wa, wa ≠ slotJ → s'.getMem wa = s.getMem wa := fun wa hne => by
        simp only [s', sr, getMem_setPC, getMem_setReg, getMem_setMem_ne hne]
      refine ⟨10, s', by omega,
        Steps.of_eq (Steps.trans h4step (Steps.trans st10 (Steps.trans st14
          (Steps.trans st15 (Steps.trans st16 (Steps.trans st17 st18)))))) (by omega) (by omega),
        rfl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [s', getReg_setPC]; rw [getReg_setReg_eq (by decide)]
      · intro r hr0 _ _ _ hr4 hr5
        simp only [s', sr, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr0), getReg_setMem,
          getReg_setReg_ne _ _ _ _ (Ne.symm hr4), getReg_setReg_ne _ _ _ _ (Ne.symm hr4),
          getReg_setReg_ne _ _ _ _ (Ne.symm hr5), getReg_setReg_ne _ _ _ _ (Ne.symm hr4)]
      · intro wa hwa; exact hs'_mem_ne wa (hwa (j' + 1) hj_le)
      · intro u v huv hv
        by_cases hu : u = j' + 1
        · subst hu
          rw [hs'_memJ, hs'_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) (by omega))]
          exact Nat.le_of_lt (hkeyR v huv hv)
        · by_cases hve : v = j' + 1
          · subst hve
            rw [hs'_memJ, hs'_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) hu)]
            by_cases huj : u = j'
            · subst huj; exact hle
            · exact Nat.le_trans (hsortL u j' (by omega) (by omega)) hle
          · rw [hs'_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) hu),
              hs'_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) hve)]
            by_cases hu_lt : u < j' + 1
            · by_cases hv_lt : v < j' + 1
              · exact hsortL u v huv hv_lt
              · exact hLR u v hu_lt (by omega) hv
            · exact hsortR u v (by omega) huv hv
      · have hrr : readArr s' arr (i + 1) =
            (List.range (j' + 1)).map (fun k => s.getMem (arr + BitVec.ofNat 64 (8 * k))) ++
            (key :: (List.range (i - (j' + 1))).map (fun k => s.getMem (arr + BitVec.ofNat 64 (8 * (j' + 2 + k))))) := by
          apply List.ext_getElem (by simp [readArr]; omega)
          intro idx h1 h2
          have hidx_lt : idx < i + 1 := by simp only [readArr, List.length_map, List.length_range] at h1; exact h1
          simp only [readArr, List.getElem_map, List.getElem_range]
          by_cases hlt : idx < j' + 1
          · rw [List.getElem_append_left (by simp [hlt])]
            simp only [List.getElem_map, List.getElem_range]
            exact hs'_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) (by omega))
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_range]
            by_cases heq : idx = j' + 1
            · subst heq; simp only [Nat.sub_self, List.getElem_cons_zero]; exact hs'_memJ
            · rw [List.getElem_cons, dif_neg (by omega)]
              simp only [List.getElem_map, List.getElem_range]
              rw [hs'_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) heq)]
              congr 3; omega
        rw [hrr]
        exact List.perm_middle
    · -- key < prev -> shift prev right to slotJ, j -= 1, loop to base + 24!
      have hult_t : BitVec.ult (s10.getReg t2) (s10.getReg t5) = true := by
        rw [h10_t2, h10_t5, BitVec.ult_eq_decide]; exact decide_eq_true (by omega)
      have st10 : Steps image s10 1 1 (((s.setReg t4 slotJ).setReg t5 prev).setPC (base + 44#64)) :=
        (step_bgeu_not_taken hf10 hult_t).of_state_eq (by
          simp only [s10, pc_setPC', setPC_setPC, add_word_const])
      have haccJ : accessValid slotJ 8 = true := arr_slot_accessValid hal hrng (by omega)
      have st11 : Steps image (((s.setReg t4 slotJ).setReg t5 prev).setPC (base + 44#64)) 1 1
          ((((s.setReg t4 slotJ).setReg t5 prev).setMem slotJ prev).setPC (base + 48#64)) :=
        (Asm.step_sd (codeAt_fetch_at hcode (i := 11) (by rfl) (decode_sd ..) rfl)
          (by simp only [getReg_setPC, signExtend12_zero, BitVec.add_zero]
              rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]; exact haccJ)).of_state_eq (by
          simp only [getReg_setPC, signExtend12_zero, BitVec.add_zero, pc_setPC', setMem_setPC, setPC_setPC, add_word_const]
          rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), getReg_setReg_eq (by decide)])
      have hj_sub : BitVec.ofNat 64 (j' + 1) + (-1#64) = BitVec.ofNat 64 j' := word_pred_ofNat (by omega)
      have st12 : Steps image ((((s.setReg t4 slotJ).setReg t5 prev).setMem slotJ prev).setPC (base + 48#64)) 1 1
          (((((s.setReg t4 slotJ).setReg t5 prev).setMem slotJ prev).setReg t3 (BitVec.ofNat 64 j')).setPC (base + 52#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 12) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
          simp only [getReg_setPC, getReg_setMem, signExtend12_neg1, pc_setPC', setReg_setPC, setPC_setPC, add_word_const]
          rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht3, hj_sub])
      set sN := ((((s.setReg t4 slotJ).setReg t5 prev).setMem slotJ prev).setReg t3 (BitVec.ofNat 64 j')).setPC (base + 24#64)
      have st13 : Steps image
          (((((s.setReg t4 slotJ).setReg t5 prev).setMem slotJ prev).setReg t3 (BitVec.ofNat 64 j')).setPC (base + 52#64))
          1 1 sN :=
        (step_jal (codeAt_fetch_at hcode (i := 13) (by rfl) (decode_jal zero 0x1FFFE4#21 (by decide)) rfl)).of_state_eq (by
          rw [setReg_zero, pc_setPC', se21_neg28, setPC_setPC]
          have hpc24 : base + 52#64 + (-28#64) = base + 24#64 := by
            rw [BitVec.add_assoc, show (52#64 : Word) + (-28#64) = 24#64 by decide]
          rw [hpc24])
      have hsN_memJ : sN.getMem slotJ = prev := by
        simp only [sN, getMem_setPC, getMem_setReg, getMem_setMem_eq]
      have hsN_mem_ne : ∀ wa, wa ≠ slotJ → sN.getMem wa = s.getMem wa := fun wa hne => by
        simp only [sN, getMem_setPC, getMem_setReg, getMem_setMem_ne hne]
      have hsN_other : ∀ r, r ≠ t3 → r ≠ t4 → r ≠ t5 → sN.getReg r = s.getReg r := by
        intro r hr3 hr4 hr5
        simp only [sN, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr3), getReg_setMem,
          getReg_setReg_ne _ _ _ _ (Ne.symm hr5), getReg_setReg_ne _ _ _ _ (Ne.symm hr4)]
      obtain ⟨c', s', hc', hsteps', hpc', ht0', hreg', hmem', hsort', hperm'⟩ := ih key sN (by omega) rfl
        ((hsN_other a0 (by decide) (by decide) (by decide)).trans ha0)
        ((hsN_other a1 (by decide) (by decide) (by decide)).trans ha1)
        ((hsN_other t0 (by decide) (by decide) (by decide)).trans ht0)
        ((hsN_other t2 (by decide) (by decide) (by decide)).trans ht2)
        (by simp only [sN, getReg_setPC]; rw [getReg_setReg_eq (by decide)])
        (fun u v huv hv => by
          rw [hsN_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) (by omega)),
            hsN_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) (by omega))]
          exact hsortL u v huv (by omega))
        (fun u v hu huv hv => by
          by_cases hue : u = j' + 1
          · subst hue
            rw [hsN_memJ, hsN_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) (by omega))]
            exact hLR j' v (by omega) huv hv
          · rw [hsN_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) hue),
              hsN_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) (by omega))]
            exact hsortR u v (by omega) huv hv)
        (fun u hu hv => by
          by_cases hue : u = j' + 1
          · subst hue; rw [hsN_memJ]; omega
          · rw [hsN_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) hue)]
            exact hkeyR u (by omega) hv)
        (fun u v hu hv hvi => by
          rw [hsN_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) (by omega))]
          by_cases hve : v = j' + 1
          · subst hve; rw [hsN_memJ]; exact hsortL u j' hu (by omega)
          · rw [hsN_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) hve)]
            exact hLR u v (by omega) (by omega) hvi)
      refine ⟨8 + c', s', by omega,
        Steps.of_eq (Steps.trans h4step (Steps.trans st10 (Steps.trans st11
          (Steps.trans st12 (Steps.trans st13 hsteps'))))) (by omega) (by omega),
        hpc', ht0',
        fun r hr0 hr1 hr2 hr3 hr4 hr5 => (hreg' r hr0 hr1 hr2 hr3 hr4 hr5).trans (hsN_other r hr3 hr4 hr5),
        fun wa hwa => (hmem' wa hwa).trans (hsN_mem_ne wa (hwa (j' + 1) hj_le)),
        hsort', ?_⟩
      have hlist_eq :
          (List.range j').map (fun k => sN.getMem (arr + BitVec.ofNat 64 (8 * k))) ++
          (List.range (i - j')).map (fun k => sN.getMem (arr + BitVec.ofNat 64 (8 * (j' + 1 + k)))) =
          (List.range (j' + 1)).map (fun k => s.getMem (arr + BitVec.ofNat 64 (8 * k))) ++
          (List.range (i - (j' + 1))).map (fun k => s.getMem (arr + BitVec.ofNat 64 (8 * (j' + 1 + 1 + k)))) := by
        apply List.ext_getElem (by simp; omega)
        intro idx h1 h2
        by_cases hlt1 : idx < j'
        · rw [List.getElem_append_left (by simp [hlt1]), List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_map, List.getElem_range]
          exact hsN_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) (by omega))
        · by_cases heq : idx = j'
          · subst heq
            rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp)]
            simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_map, List.getElem_range, Nat.add_zero]
            exact hsN_memJ
          · have hidx_lt : idx < i := by simp only [List.length_append, List.length_map, List.length_range] at h1; omega
            rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
            have hidx_eq : j' + 1 + (idx - j') = j' + 1 + 1 + (idx - (j' + 1)) := by omega
            rw [hidx_eq]
            exact hsN_mem_ne _ (arr_slot_ne hrng (by omega) (by omega) (by omega))
      rw [hlist_eq] at hperm'
      exact hperm'

/-- Outer loop of `procSortWords` starting at `pc = base + 4`, `t0 = i`, with `rem = n - i`. -/
private theorem procSortWords_outer {image : Image} {base arr : Word} {n : Nat}
    (hcode : CodeAt image base procSortWords)
    (hal : arr.toNat % 8 = 0)
    (hrng : arr.toNat + 8 * n ≤ MEMORY_BYTES) :
    ∀ (rem i : Nat) (s : MachineState),
      i + rem = n →
      1 ≤ i →
      s.pc = base + 4#64 →
      s.getReg a0 = arr →
      s.getReg a1 = BitVec.ofNat 64 n →
      s.getReg t0 = BitVec.ofNat 64 i →
      (s.getReg ra).toNat % 2 = 0 →
      (∀ u v, u < v → v < i →
        (s.getMem (arr + BitVec.ofNat 64 (8 * u))).toNat ≤ (s.getMem (arr + BitVec.ofNat 64 (8 * v))).toNat) →
      ∃ (c : Nat) (s' : MachineState),
        c ≤ 2 + rem * (12 + 8 * n) ∧
        Steps image s c c s' ∧
        s'.pc = s.getReg ra ∧
        (∀ r : Reg, r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → s'.getReg r = s.getReg r) ∧
        (∀ wa : Word, (∀ k < n, wa ≠ arr + BitVec.ofNat 64 (8 * k)) → s'.getMem wa = s.getMem wa) ∧
        (readArr s' arr n).Perm (readArr s arr n) ∧
        (readArr s' arr n).Pairwise (fun u v => u.toNat ≤ v.toNat) := by
  intro rem
  induction rem with
  | zero =>
    intro i s hsum _ hpc _ ha1 ht0 hra hsort
    have hi_eq : i = n := by omega
    subst i
    have hn_lt : n < 2 ^ 64 := by unfold MEMORY_BYTES at hrng; omega
    have hf1 : fetch image s = some (.base (.BGEU t0 a1 72#13)) :=
      codeAt_fetch_at hcode (i := 1) (by rfl) (decode_bgeu t0 a1 72#13 (by decide)) hpc
    have hult_f : BitVec.ult (s.getReg t0) (s.getReg a1) = false := by
      rw [ht0, ha1, BitVec.ult_eq_decide]; exact decide_eq_false (Nat.lt_irrefl _)
    have st1 : Steps image s 1 1 (s.setPC (base + 76#64)) :=
      (step_bgeu_taken hf1 hult_f).of_state_eq (by rw [hpc, se13_72, add_word_const])
    have st19 : Steps image (s.setPC (base + 76#64)) 1 1 (s.setPC (s.getReg ra)) :=
      (step_jalr (codeAt_fetch_at hcode (i := 19) (by rfl) (decode_jalr ..) rfl)).of_state_eq (by
        rw [setReg_zero, getReg_setPC, mask_even_word _ hra, setPC_setPC])
    refine ⟨2, s.setPC (s.getReg ra), by omega,
      Steps.of_eq (Steps.trans st1 st19) (by omega) (by omega),
      rfl, fun r _ _ _ _ _ _ => getReg_setPC, fun wa _ => getMem_setPC, ?_, ?_⟩
    · have : readArr (s.setPC (s.getReg ra)) arr n = readArr s arr n := by simp [readArr]
      rw [this]
    · rw [List.pairwise_iff_getElem]
      intro u v hu hv huv
      simp only [readArr, List.getElem_map, List.getElem_range, getMem_setPC]
      exact hsort u v huv (by simp only [readArr, List.length_map, List.length_range] at hv; exact hv)
  | succ rem' ih =>
    intro i s hsum hi1 hpc ha0 ha1 ht0 hra hsort
    have hi_lt : i < n := by omega
    have hn_lt : n < 2 ^ 64 := by unfold MEMORY_BYTES at hrng; omega
    have hf1 : fetch image s = some (.base (.BGEU t0 a1 72#13)) :=
      codeAt_fetch_at hcode (i := 1) (by rfl) (decode_bgeu t0 a1 72#13 (by decide)) hpc
    have hult_t : BitVec.ult (s.getReg t0) (s.getReg a1) = true := by
      rw [ht0, ha1, BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn_lt]
      exact decide_eq_true hi_lt
    have st1 : Steps image s 1 1 (s.setPC (base + 8#64)) :=
      (step_bgeu_not_taken hf1 hult_t).of_state_eq (by rw [hpc, add_word_const])
    have st2 : Steps image (s.setPC (base + 8#64)) 1 1
        ((s.setReg t1 (BitVec.ofNat 64 (8 * i))).setPC (base + 12#64)) :=
      (step_slli (codeAt_fetch_at hcode (i := 2) (by rfl) (decode_slli ..) rfl)).of_state_eq (by
        rw [getReg_setPC, ht0, word_shl3 i (by unfold MEMORY_BYTES at hrng; omega),
          pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    set slotI := arr + BitVec.ofNat 64 (8 * i)
    have st3 : Steps image ((s.setReg t1 (BitVec.ofNat 64 (8 * i))).setPC (base + 12#64)) 1 1
        ((s.setReg t1 slotI).setPC (base + 16#64)) :=
      (step_add (codeAt_fetch_at hcode (i := 3) (by rfl) (decode_add ..) rfl)).of_state_eq (by
        simp only [getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), ha0, getReg_setReg_eq (by decide),
          pc_setPC', setReg_setPC, setReg_setReg_same, setPC_setPC, add_word_const])
    have haccI : accessValid slotI 8 = true := arr_slot_accessValid hal hrng hi_lt
    set key := s.getMem slotI
    have st4 : Steps image ((s.setReg t1 slotI).setPC (base + 16#64)) 1 1
        (((s.setReg t1 slotI).setReg t2 key).setPC (base + 20#64)) :=
      (Asm.step_ld (codeAt_fetch_at hcode (i := 4) (by rfl) (decode_ld ..) rfl)
        (by rw [getReg_setPC, getReg_setReg_eq (by decide), signExtend12_zero, BitVec.add_zero]; exact haccI)).of_state_eq (by
        rw [getReg_setPC, getReg_setReg_eq (by decide), signExtend12_zero, BitVec.add_zero,
          getMem_setPC, getMem_setReg, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    set sIn := (((s.setReg t1 slotI).setReg t2 key).setReg t3 (BitVec.ofNat 64 i)).setPC (base + 24#64)
    have st5 : Steps image (((s.setReg t1 slotI).setReg t2 key).setPC (base + 20#64)) 1 1 sIn :=
      (step_addi (codeAt_fetch_at hcode (i := 5) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        simp only [getReg_setPC, signExtend12_zero, BitVec.add_zero, pc_setPC', setReg_setPC, setPC_setPC, add_word_const]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht0])
    have hsIn_other : ∀ r, r ≠ t1 → r ≠ t2 → r ≠ t3 → sIn.getReg r = s.getReg r := by
      intro r hr1 hr2 hr3
      simp only [sIn, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr3), getReg_setReg_ne _ _ _ _ (Ne.symm hr2),
        getReg_setReg_ne _ _ _ _ (Ne.symm hr1)]
    have hsIn_mem : ∀ wa, sIn.getMem wa = s.getMem wa := fun wa => by
      simp only [sIn, getMem_setPC, getMem_setReg]
    obtain ⟨cIn, s1, hcIn, hstepsIn, hpc1, ht01, hreg1, hmem1, hsort1, hperm1⟩ :=
      procSortWords_inner hcode hal hrng hi_lt i key sIn (le_refl _) rfl
        ((hsIn_other a0 (by decide) (by decide) (by decide)).trans ha0)
        ((hsIn_other a1 (by decide) (by decide) (by decide)).trans ha1)
        ((hsIn_other t0 (by decide) (by decide) (by decide)).trans ht0)
        (by simp only [sIn, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)])
        (by simp only [sIn, getReg_setPC]; rw [getReg_setReg_eq (by decide)])
        (fun u v huv hv => by rw [hsIn_mem, hsIn_mem]; exact hsort u v huv hv)
        (fun _ _ hu _ hv => by omega)
        (fun _ hu hv => by omega)
        (fun _ _ _ hv hvi => by omega)
    have hperm_full : (readArr s1 arr n).Perm (readArr s arr n) := by
      have hsplit1 : readArr s1 arr n =
          readArr s1 arr (i + 1) ++ (List.range (n - (i + 1))).map (fun k => s1.getMem (arr + BitVec.ofNat 64 (8 * (i + 1 + k)))) := by
        apply List.ext_getElem (by simp [readArr]; omega)
        intro idx h1 h2
        have hidx_lt : idx < n := by simp only [readArr, List.length_map, List.length_range] at h1; exact h1
        simp only [readArr, List.getElem_map, List.getElem_range]
        by_cases hlt : idx < i + 1
        · rw [List.getElem_append_left (by simp [hlt])]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
          congr 3; omega
      have hsplit0 : readArr s arr n =
          (readArr s arr i ++ [key]) ++ (List.range (n - (i + 1))).map (fun k => s.getMem (arr + BitVec.ofNat 64 (8 * (i + 1 + k)))) := by
        apply List.ext_getElem (by simp [readArr]; omega)
        intro idx h1 h2
        have hidx_lt : idx < n := by simp only [readArr, List.length_map, List.length_range] at h1; exact h1
        simp only [readArr, List.getElem_map, List.getElem_range]
        by_cases hlt : idx < i + 1
        · rw [List.getElem_append_left (by simp; omega)]
          by_cases hlti : idx < i
          · rw [List.getElem_append_left (by simp [hlti])]; simp
          · have heq : idx = i := by omega
            subst heq
            rw [List.getElem_append_right (by simp)]
            simp [key, slotI]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_map, List.length_range, List.length_singleton, List.getElem_map, List.getElem_range]
          congr 3; omega
      have htail_eq :
          (List.range (n - (i + 1))).map (fun k => s1.getMem (arr + BitVec.ofNat 64 (8 * (i + 1 + k)))) =
          (List.range (n - (i + 1))).map (fun k => s.getMem (arr + BitVec.ofNat 64 (8 * (i + 1 + k)))) := by
        apply List.ext_getElem (by simp)
        intro idx h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [hmem1 _ (fun k hk => arr_slot_ne hrng (by simp at h1; omega) (by omega) (by omega)), hsIn_mem]
      have hhead_perm : (readArr s1 arr (i + 1)).Perm (readArr s arr i ++ [key]) := by
        simp only [Nat.sub_self, List.range_zero, List.map_nil, List.append_nil, hsIn_mem] at hperm1
        exact hperm1.trans (List.perm_append_singleton key (readArr s arr i)).symm
      rw [hsplit1, hsplit0, htail_eq]
      exact hhead_perm.append_right _
    obtain ⟨c', s', hc', hsteps', hpc', hreg', hmem', hperm', hpair'⟩ := ih (i + 1) s1 (by omega) (by omega) hpc1
      ((hreg1 a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hsIn_other a0 (by decide) (by decide) (by decide)).trans ha0))
      ((hreg1 a1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hsIn_other a1 (by decide) (by decide) (by decide)).trans ha1))
      ht01
      (by rw [hreg1 ra (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hsIn_other ra (by decide) (by decide) (by decide)]; exact hra)
      (fun u v huv hv => hsort1 u v huv (by omega))
    have hstep_le : 5 + cIn + c' ≤ 2 + (rem' + 1) * (12 + 8 * n) := by
      have : (rem' + 1) * (12 + 8 * n) = rem' * (12 + 8 * n) + (12 + 8 * n) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    refine ⟨5 + cIn + c', s', hstep_le,
      Steps.of_eq (Steps.trans st1 (Steps.trans st2 (Steps.trans st3 (Steps.trans st4
        (Steps.trans st5 (Steps.trans hstepsIn hsteps')))))) (by omega) (by omega),
      hpc'.trans ((hreg1 ra (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (hsIn_other ra (by decide) (by decide) (by decide))),
      fun r hr0 hr1 hr2 hr3 hr4 hr5 =>
        (hreg' r hr0 hr1 hr2 hr3 hr4 hr5).trans
          ((hreg1 r hr0 hr1 hr2 hr3 hr4 hr5).trans (hsIn_other r hr1 hr2 hr3)),
      fun wa hwa =>
        (hmem' wa hwa).trans ((hmem1 wa (fun k hk => hwa k (by omega))).trans (hsIn_mem wa)),
      hperm'.trans hperm_full, hpair'⟩

/-- **Main verified specification of `procSortWords` (20 insns / 80 B).** -/
theorem procSortWords_spec {image : Image} {base : Word}
    (hcode : CodeAt image base procSortWords)
    (n : Nat) (s : MachineState)
    (hpc : s.pc = base)
    (ha1 : s.getReg a1 = BitVec.ofNat 64 n)
    (hal : (s.getReg a0).toNat % 8 = 0)
    (hrng : (s.getReg a0).toNat + 8 * n ≤ MEMORY_BYTES)
    (hra : (s.getReg ra).toNat % 2 = 0) :
    ∃ (c : Nat) (s' : MachineState),
      c ≤ 3 + n * (12 + 8 * n) ∧
      Steps image s c c s' ∧
      s'.pc = s.getReg ra ∧
      (∀ r : Reg, r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → s'.getReg r = s.getReg r) ∧
      (∀ wa : Word, (∀ k < n, wa ≠ s.getReg a0 + BitVec.ofNat 64 (8 * k)) → s'.getMem wa = s.getMem wa) ∧
      (readArr s' (s.getReg a0) n).Perm (readArr s (s.getReg a0) n) ∧
      (readArr s' (s.getReg a0) n).Pairwise (fun u v => u.toNat ≤ v.toNat) := by
  set arr := s.getReg a0
  have st0 : Steps image s 1 1 ((s.setReg t0 1#64).setPC (base + 4#64)) :=
    (step_addi (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_addi ..) (by simpa using hpc))).of_state_eq (by
      rw [getReg_zero, signExtend12_one, BitVec.zero_add, hpc])
  by_cases hn0 : n = 0
  · subst hn0
    have hf1 : fetch image ((s.setReg t0 1#64).setPC (base + 4#64)) = some (.base (.BGEU t0 a1 72#13)) :=
      codeAt_fetch_at hcode (i := 1) (by rfl) (decode_bgeu t0 a1 72#13 (by decide)) rfl
    have hult_f : BitVec.ult (((s.setReg t0 1#64).setPC (base + 4#64)).getReg t0)
        (((s.setReg t0 1#64).setPC (base + 4#64)).getReg a1) = false := by
      rw [getReg_setPC, getReg_setReg_eq (by decide), getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), ha1]
      decide
    have st1 : Steps image ((s.setReg t0 1#64).setPC (base + 4#64)) 1 1 ((s.setReg t0 1#64).setPC (base + 76#64)) :=
      (step_bgeu_taken hf1 hult_f).of_state_eq (by simp only [pc_setPC', se13_72, setPC_setPC, add_word_const])
    have st19 : Steps image ((s.setReg t0 1#64).setPC (base + 76#64)) 1 1 ((s.setReg t0 1#64).setPC (s.getReg ra)) :=
      (step_jalr (codeAt_fetch_at hcode (i := 19) (by rfl) (decode_jalr ..) rfl)).of_state_eq (by
        rw [setReg_zero, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), mask_even_word _ hra, setPC_setPC])
    refine ⟨3, (s.setReg t0 1#64).setPC (s.getReg ra), by omega,
      Steps.of_eq (Steps.trans st0 (Steps.trans st1 st19)) (by omega) (by omega),
      rfl, fun r hr0 _ _ _ _ _ => by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hr0)],
      fun wa _ => by simp only [getMem_setPC, getMem_setReg],
      by simp [readArr], by simp [readArr]⟩
  · have hn1 : 1 ≤ n := by omega
    obtain ⟨c', s', hc', hsteps', hpc', hreg', hmem', hperm', hpair'⟩ :=
      procSortWords_outer hcode hal hrng (n - 1) 1 ((s.setReg t0 1#64).setPC (base + 4#64))
        (by omega) (le_refl _) rfl
        (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)])
        (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), ha1])
        (by rw [getReg_setPC, getReg_setReg_eq (by decide)])
        (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]; exact hra)
        (fun _ _ huv hv => by omega)
    have hread0 : readArr ((s.setReg t0 1#64).setPC (base + 4#64)) arr n = readArr s arr n := by
      simp [readArr]
    rw [hread0] at hperm'
    have hc_le : 1 + c' ≤ 3 + n * (12 + 8 * n) := by
      have : (n - 1) * (12 + 8 * n) ≤ n * (12 + 8 * n) := Nat.mul_le_mul_right _ (by omega)
      omega
    refine ⟨1 + c', s', hc_le,
      Steps.of_eq (Steps.trans st0 hsteps') (by omega) (by omega),
      hpc'.trans (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide)]),
      fun r hr0 hr1 hr2 hr3 hr4 hr5 =>
        (hreg' r hr0 hr1 hr2 hr3 hr4 hr5).trans (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (Ne.symm hr0)]),
      fun wa hwa => (hmem' wa hwa).trans (by simp only [getMem_setPC, getMem_setReg]),
      hperm', hpair'⟩


/-! ### 4. `procOctCount` refinement (strict distinctness + `a`-level Octopus count) -/

private theorem step_srl {image : Image} {s : MachineState} {rd rs1 rs2 : Reg}
    (hf : fetch image s = some (.base (.SRL rd rs1 rs2))) :
    Steps image s 1 1
      ((s.setReg rd (s.getReg rs1 >>> ((s.getReg rs2).toNat % 64))).setPC (s.pc + 4#64)) :=
  Steps.step hf (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) (Steps.refl _)

private theorem gp_add_slot_200 {k : Nat} (hk : k ≤ 32) :
    ((0x2000#64 : Word) + BitVec.ofNat 64 (8 * k)) + 0x200#64 = 0x2200#64 + BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : ((0x2000#64 : Word) + BitVec.ofNat 64 (8 * k)).toNat = 0x2000 + 8 * k :=
    arr_slot_toNat (n := 33) (by rw [show (0x2000#64 : Word).toNat = 0x2000 by decide]; unfold MEMORY_BYTES; omega) (by omega)
  have h2 : ((0x2200#64 : Word) + BitVec.ofNat 64 (8 * k)).toNat = 0x2200 + 8 * k :=
    arr_slot_toNat (n := 33) (by rw [show (0x2200#64 : Word).toNat = 0x2200 by decide]; unfold MEMORY_BYTES; omega) (by omega)
  rw [BitVec.toNat_add, h1, h2, show (0x200#64 : Word).toNat = 0x200 by decide,
    Nat.mod_eq_of_lt (by omega)]; omega

private theorem gp_add_slot_520 {k : Nat} (hk : k ≤ 32) :
    ((0x2000#64 : Word) + BitVec.ofNat 64 (8 * k)) + 0x520#64 = 0x2520#64 + BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : ((0x2000#64 : Word) + BitVec.ofNat 64 (8 * k)).toNat = 0x2000 + 8 * k :=
    arr_slot_toNat (n := 33) (by rw [show (0x2000#64 : Word).toNat = 0x2000 by decide]; unfold MEMORY_BYTES; omega) (by omega)
  have h2 : ((0x2520#64 : Word) + BitVec.ofNat 64 (8 * k)).toNat = 0x2520 + 8 * k :=
    arr_slot_toNat (n := 33) (by rw [show (0x2520#64 : Word).toNat = 0x2520 by decide]; unfold MEMORY_BYTES; omega) (by omega)
  rw [BitVec.toNat_add, h1, h2, show (0x520#64 : Word).toNat = 0x520 by decide,
    Nat.mod_eq_of_lt (by omega)]; omega

private theorem gp_add_slot_528 {k : Nat} (hk : k ≤ 31) :
    ((0x2000#64 : Word) + BitVec.ofNat 64 (8 * k)) + 0x528#64 = 0x2520#64 + BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : ((0x2000#64 : Word) + BitVec.ofNat 64 (8 * k)).toNat = 0x2000 + 8 * k :=
    arr_slot_toNat (n := 33) (by rw [show (0x2000#64 : Word).toNat = 0x2000 by decide]; unfold MEMORY_BYTES; omega) (by omega)
  have h2 : ((0x2520#64 : Word) + BitVec.ofNat 64 (8 * (k + 1))).toNat = 0x2520 + 8 * (k + 1) :=
    arr_slot_toNat (n := 33) (by rw [show (0x2520#64 : Word).toNat = 0x2520 by decide]; unfold MEMORY_BYTES; omega) (by omega)
  rw [BitVec.toNat_add, h1, h2, show (0x528#64 : Word).toNat = 0x528 by decide,
    Nat.mod_eq_of_lt (by omega)]; omega

private theorem word_and1_eq_zero_iff (x : Word) :
    (x &&& 1#64 = 0#64) ↔ x.toNat % 2 = 0 := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, show (1#64 : Word).toNat = 1 by decide,
      show (0#64 : Word).toNat = 0 by decide, Nat.and_one_is_mod] at ht
    exact ht
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : Word).toNat = 1 by decide,
      show (0#64 : Word).toNat = 0 by decide, Nat.and_one_is_mod]
    exact h

private theorem word_xor1_eq_iff_add1 {x y : Word} (hx_even : x.toNat % 2 = 0) (hx_lt : x.toNat + 1 < 2 ^ 64) :
    (y ^^^ 1#64 = x) ↔ y.toNat = x.toNat + 1 := by
  have hx1 : x ^^^ 1#64 = BitVec.ofNat 64 (x.toNat + 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
    rw [show x.getLsbD b = x.toNat.testBit b from rfl]
    cases b with
    | zero =>
      have h0 : x.toNat.testBit 0 = false := by
        rw [Nat.testBit_zero]; exact decide_eq_false (by omega)
      have h1 : Nat.testBit 1 0 = true := by decide
      have h2 : (x.toNat + 1).testBit 0 = true := by
        rw [Nat.testBit_zero]; exact decide_eq_true (by omega)
      rw [h0, h1, h2]; rfl
    | succ b' =>
      have h1 : Nat.testBit 1 (b' + 1) = false := by
        rw [Nat.testBit_succ]; simp
      have h2 : (x.toNat + 1).testBit (b' + 1) = x.toNat.testBit (b' + 1) := by
        rw [Nat.testBit_succ, Nat.testBit_succ, show (x.toNat + 1) / 2 = x.toNat / 2 by omega]
      rw [h1, Bool.xor_false, h2]
  constructor
  · intro h
    have hy : y = x ^^^ 1#64 := by
      calc y = (y ^^^ 1#64) ^^^ 1#64 := by simp [BitVec.xor_assoc]
        _ = x ^^^ 1#64 := by rw [h]
    rw [hy, hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx_lt]
  · intro h
    have hy : y = x ^^^ 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [h, hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx_lt]
    rw [hy, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem word_ushr1_toNat (x : Word) :
    (x >>> (1#6 : BitVec 6).toNat) = BitVec.ofNat 64 (x.toNat / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, show (1#6 : BitVec 6).toNat = 1 by decide,
    Nat.shiftRight_eq_div_pow, Nat.pow_one, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

/-- Phase A of `procOctCount` (`pc = base + 16`): checks strict `<` on `idxs[i..k)` and copies to `OCT_AUX[i..k)`. -/
private theorem procOctCount_phaseA {image : Image} {base : Word} {k sh : Nat}
    (hcode : CodeAt image base procOctCount)
    (hk_pos : 1 ≤ k) (hk_le : k ≤ 16) (hsh : sh < 64) :
    ∀ (rem i : Nat) (s : MachineState),
      i + rem = k →
      1 ≤ i →
      s.pc = base + 16#64 →
      s.getReg gp = 0x2000#64 →
      s.getReg a0 = BitVec.ofNat 64 k →
      s.getReg a2 = BitVec.ofNat 64 sh →
      s.getReg t1 = BitVec.ofNat 64 i →
      s.getReg t0 = (s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * (i - 1)))) >>> sh →
      (s.getReg ra).toNat % 2 = 0 →
      (∀ u < i, s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * u)) =
                (s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> sh) →
      (∀ u, u + 1 < i →
        ((s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> sh).toNat <
        ((s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * (u + 1)))) >>> sh).toNat) →
      let idxs := (List.range k).map fun u => ((s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> sh).toNat
      (idxs.Pairwise (· < ·) →
        ∃ (c : Nat) (s' : MachineState),
          c ≤ 1 + 10 * rem ∧
          Steps image s c c s' ∧
          s'.pc = base + 56#64 ∧
          (∀ r : Reg, r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → s'.getReg r = s.getReg r) ∧
          (∀ wa : Word, (wa.toNat < 0x2520 ∨ 0x2520 + 8 * k ≤ wa.toNat) → s'.getMem wa = s.getMem wa) ∧
          (∀ u < k, s'.getMem (0x2520#64 + BitVec.ofNat 64 (8 * u)) =
                    (s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> sh)) ∧
      (¬ idxs.Pairwise (· < ·) →
        ∃ (c : Nat) (s' : MachineState),
          c ≤ 10 * rem + 8 ∧
          Steps image s c c s' ∧
          s'.pc = s.getReg ra ∧
          s'.getReg a0 = 0x7FF#64 ∧
          (∀ r : Reg, r ≠ a0 → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → s'.getReg r = s.getReg r) ∧
          (∀ wa : Word, (wa.toNat < 0x2520 ∨ 0x2520 + 8 * k ≤ wa.toNat) → s'.getMem wa = s.getMem wa)) := by
  intro rem
  induction rem with
  | zero =>
    intro i s hsum _ hpc hgp ha0 _ ht1 _ _ hcopy hinc
    have hi_eq : i = k := by omega
    subst i
    have hpair : ((List.range k).map fun u => ((s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> sh).toNat).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro u v hu hv huv
      simp only [List.length_map, List.length_range] at hu hv
      simp only [List.getElem_map, List.getElem_range]
      have hchain : ∀ d, u + d + 1 < k →
          ((s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> sh).toNat <
          ((s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * (u + d + 1)))) >>> sh).toNat := by
        intro d
        induction d with
        | zero => intro hlt; simpa using hinc u hlt
        | succ d' ihd =>
          intro hlt
          exact Nat.lt_trans (ihd (by omega)) (by simpa [Nat.add_assoc] using hinc (u + d' + 1) (by omega))
      have hd : v = u + (v - u - 1) + 1 := by omega
      rw [hd]; exact hchain (v - u - 1) (by omega)
    constructor
    · intro _
      have hf4 : fetch image s = some (.base (.BGEU t1 a0 40#13)) :=
        codeAt_fetch_at hcode (i := 4) (by rfl) (decode_bgeu t1 a0 40#13 (by decide)) hpc
      have hult_f : BitVec.ult (s.getReg t1) (s.getReg a0) = false := by
        rw [ht1, ha0, BitVec.ult_eq_decide]; exact decide_eq_false (Nat.lt_irrefl _)
      have st4 : Steps image s 1 1 (s.setPC (base + 56#64)) :=
        (step_bgeu_taken hf4 hult_f).of_state_eq (by rw [hpc, se13_40, add_word_const])
      exact ⟨1, s.setPC (base + 56#64), by omega, st4, rfl,
        fun _ _ _ _ _ => getReg_setPC, fun _ _ => getMem_setPC,
        fun u hu => (getMem_setPC ..).trans (hcopy u hu)⟩
    · intro hnot; exact absurd hpair hnot
  | succ rem' ih =>
    intro i s hsum hi1 hpc hgp ha0 ha2 ht1 ht0 hra hcopy hinc
    have hi_lt : i < k := by omega
    have hf4 : fetch image s = some (.base (.BGEU t1 a0 40#13)) :=
      codeAt_fetch_at hcode (i := 4) (by rfl) (decode_bgeu t1 a0 40#13 (by decide)) hpc
    have hult_t : BitVec.ult (s.getReg t1) (s.getReg a0) = true := by
      rw [ht1, ha0, BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_true hi_lt
    have st4 : Steps image s 1 1 (s.setPC (base + 20#64)) :=
      (step_bgeu_not_taken hf4 hult_t).of_state_eq (by rw [hpc, add_word_const])
    have st5 : Steps image (s.setPC (base + 20#64)) 1 1
        ((s.setReg t2 (BitVec.ofNat 64 (8 * i))).setPC (base + 24#64)) :=
      (step_slli (codeAt_fetch_at hcode (i := 5) (by rfl) (decode_slli ..) rfl)).of_state_eq (by
        rw [getReg_setPC, ht1, word_shl3 i (by omega), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    set pGp := (0x2000#64 : Word) + BitVec.ofNat 64 (8 * i)
    have st6 : Steps image ((s.setReg t2 (BitVec.ofNat 64 (8 * i))).setPC (base + 24#64)) 1 1
        ((s.setReg t2 pGp).setPC (base + 28#64)) :=
      (step_add (codeAt_fetch_at hcode (i := 6) (by rfl) (decode_add ..) rfl)).of_state_eq (by
        simp only [getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (by decide), hgp, getReg_setReg_eq (by decide),
          pc_setPC', setReg_setPC, setReg_setReg_same, setPC_setPC, add_word_const])
    have hslot200 : pGp + signExtend12 0x200#12 = 0x2200#64 + BitVec.ofNat 64 (8 * i) := by
      rw [se12_200]; exact gp_add_slot_200 (by omega)
    have hacc200 : accessValid (0x2200#64 + BitVec.ofNat 64 (8 * i)) 8 = true :=
      arr_slot_accessValid (n := 16) (by decide)
        (by rw [show (0x2200#64 : Word).toNat = 0x2200 by decide]; unfold MEMORY_BYTES; omega) (by omega)
    set raw := s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * i))
    have st7 : Steps image ((s.setReg t2 pGp).setPC (base + 28#64)) 1 1
        (((s.setReg t2 pGp).setReg t3 raw).setPC (base + 32#64)) :=
      (Asm.step_ld (codeAt_fetch_at hcode (i := 7) (by rfl) (decode_ld ..) rfl)
        (by rw [getReg_setPC, getReg_setReg_eq (by decide), hslot200]; exact hacc200)).of_state_eq (by
        rw [getReg_setPC, getReg_setReg_eq (by decide), hslot200, getMem_setPC, getMem_setReg,
          pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    set cur := raw >>> sh
    have hsh_mod : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt hsh]
    have st8 : Steps image (((s.setReg t2 pGp).setReg t3 raw).setPC (base + 32#64)) 1 1
        (((s.setReg t2 pGp).setReg t3 cur).setPC (base + 36#64)) :=
      (step_srl (codeAt_fetch_at hcode (i := 8) (by rfl) (decode_srl ..) rfl)).of_state_eq (by
        simp only [getReg_setPC]
        rw [getReg_setReg_eq (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), ha2, hsh_mod,
          pc_setPC', setReg_setPC, setReg_setReg_same, setPC_setPC, add_word_const])
    set s9 := ((s.setReg t2 pGp).setReg t3 cur).setPC (base + 36#64)
    have h5step : Steps image s 5 5 s9 :=
      Steps.of_eq (Steps.trans st4 (Steps.trans st5 (Steps.trans st6 (Steps.trans st7 st8)))) (by omega) (by omega)
    have hf9 : fetch image s9 = some (.base (.BGEU t0 t3 144#13)) :=
      codeAt_fetch_at hcode (i := 9) (by rfl) (decode_bgeu t0 t3 144#13 (by decide)) rfl
    have h9_t0 : s9.getReg t0 = (s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * (i - 1)))) >>> sh := by
      simp only [s9, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht0]
    have h9_t3 : s9.getReg t3 = cur := by
      simp only [s9, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
    set prev := (s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * (i - 1)))) >>> sh
    by_cases hlt : prev.toNat < cur.toNat
    · -- prev < cur -> store cur to OCT_AUX[i], advance i, loop
      have hult_step : BitVec.ult (s9.getReg t0) (s9.getReg t3) = true := by
        rw [h9_t0, h9_t3, BitVec.ult_eq_decide]; exact decide_eq_true hlt
      have st9 : Steps image s9 1 1 (((s.setReg t2 pGp).setReg t3 cur).setPC (base + 40#64)) :=
        (step_bgeu_not_taken hf9 hult_step).of_state_eq (by
          simp only [s9, pc_setPC', setPC_setPC, add_word_const])
      have hslot520 : pGp + signExtend12 0x520#12 = 0x2520#64 + BitVec.ofNat 64 (8 * i) := by
        rw [se12_520]; exact gp_add_slot_520 (by omega)
      have hacc520 : accessValid (0x2520#64 + BitVec.ofNat 64 (8 * i)) 8 = true :=
        arr_slot_accessValid (n := 16) (by decide)
          (by rw [show (0x2520#64 : Word).toNat = 0x2520 by decide]; unfold MEMORY_BYTES; omega) (by omega)
      set s10 := ((s.setReg t2 pGp).setReg t3 cur).setMem (0x2520#64 + BitVec.ofNat 64 (8 * i)) cur
      have st10 : Steps image (((s.setReg t2 pGp).setReg t3 cur).setPC (base + 40#64)) 1 1 (s10.setPC (base + 44#64)) :=
        (Asm.step_sd (codeAt_fetch_at hcode (i := 10) (by rfl) (decode_sd ..) rfl)
          (by simp only [getReg_setPC]
              rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hslot520]; exact hacc520)).of_state_eq (by
          simp only [getReg_setPC, pc_setPC', setMem_setPC, setPC_setPC, add_word_const]
          rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), getReg_setReg_eq (by decide), hslot520])
      have st11 : Steps image (s10.setPC (base + 44#64)) 1 1 ((s10.setReg t0 cur).setPC (base + 48#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 11) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
          simp only [s10, getReg_setPC, getReg_setMem, signExtend12_zero, BitVec.add_zero, pc_setPC', setReg_setPC, setPC_setPC, add_word_const]
          rw [getReg_setReg_eq (by decide)])
      have hi_add1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have st12 : Steps image ((s10.setReg t0 cur).setPC (base + 48#64)) 1 1
          (((s10.setReg t0 cur).setReg t1 (BitVec.ofNat 64 (i + 1))).setPC (base + 52#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 12) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
          simp only [s10, getReg_setPC, signExtend12_one, pc_setPC', setReg_setPC, setPC_setPC, add_word_const]
          rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setMem,
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht1, hi_add1])
      set sN := ((s10.setReg t0 cur).setReg t1 (BitVec.ofNat 64 (i + 1))).setPC (base + 16#64)
      have st13 : Steps image (((s10.setReg t0 cur).setReg t1 (BitVec.ofNat 64 (i + 1))).setPC (base + 52#64)) 1 1 sN :=
        (step_jal (codeAt_fetch_at hcode (i := 13) (by rfl) (decode_jal zero 0x1FFFDC#21 (by decide)) rfl)).of_state_eq (by
          rw [setReg_zero, pc_setPC', se21_neg36, setPC_setPC]
          have hpc16 : base + 52#64 + (-36#64) = base + 16#64 := by
            rw [BitVec.add_assoc, show (52#64 : Word) + (-36#64) = 16#64 by decide]
          rw [hpc16])
      have hsN_other : ∀ r, r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → sN.getReg r = s.getReg r := by
        intro r hr0 hr1 hr2 hr3
        simp only [sN, s10, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr1), getReg_setReg_ne _ _ _ _ (Ne.symm hr0), getReg_setMem,
          getReg_setReg_ne _ _ _ _ (Ne.symm hr3), getReg_setReg_ne _ _ _ _ (Ne.symm hr2)]
      have hsN_mem_ne : ∀ wa, wa ≠ 0x2520#64 + BitVec.ofNat 64 (8 * i) → sN.getMem wa = s.getMem wa := fun wa hne => by
        simp only [sN, s10, getMem_setPC, getMem_setReg, getMem_setMem_ne hne]
      have hsN_mem_2200 : ∀ u < k, sN.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u)) =
          s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u)) := fun u hu => by
        apply hsN_mem_ne; intro heq; have ht := congrArg BitVec.toNat heq
        rw [arr_slot_toNat (n := 16) (by rw [show (0x2200#64 : Word).toNat = 0x2200 by decide]; unfold MEMORY_BYTES; omega) (by omega),
          arr_slot_toNat (n := 16) (by rw [show (0x2520#64 : Word).toNat = 0x2520 by decide]; unfold MEMORY_BYTES; omega) (by omega),
          show (0x2200#64 : Word).toNat = 0x2200 by decide,
          show (0x2520#64 : Word).toNat = 0x2520 by decide] at ht; omega
      have hidxs_eq :
          (List.range k).map (fun u => ((sN.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> sh).toNat) =
          (List.range k).map (fun u => ((s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> sh).toNat) := by
        apply List.map_congr_left; intro u hu; rw [List.mem_range] at hu; rw [hsN_mem_2200 u hu]
      have hih := ih (i + 1) sN (by omega) (by omega) rfl
        ((hsN_other gp (by decide) (by decide) (by decide) (by decide)).trans hgp)
        ((hsN_other a0 (by decide) (by decide) (by decide) (by decide)).trans ha0)
        ((hsN_other a2 (by decide) (by decide) (by decide) (by decide)).trans ha2)
        (by simp only [sN, getReg_setPC]; rw [getReg_setReg_eq (by decide)])
        (by simp only [sN, getReg_setPC, Nat.add_sub_cancel]
            rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hsN_mem_2200 i hi_lt])
        (by rw [hsN_other ra (by decide) (by decide) (by decide) (by decide)]; exact hra)
        (fun u hu => by
          rw [hsN_mem_2200 u (by omega)]
          by_cases hue : u = i
          · subst hue; simp only [sN, s10, getMem_setPC, getMem_setReg, getMem_setMem_eq]; rfl
          · rw [hsN_mem_ne _ (arr_slot_ne (n := 16) (by rw [show (0x2520#64 : Word).toNat = 0x2520 by decide]; unfold MEMORY_BYTES; omega) (by omega) (by omega) hue)]
            exact hcopy u (by omega))
        (fun u hu => by
          rw [hsN_mem_2200 u (by omega), hsN_mem_2200 (u + 1) (by omega)]
          by_cases hue : u + 1 = i
          · have hu_eq : u = i - 1 := by omega
            subst hu_eq; rw [hue]; exact hlt
          · exact hinc u (by omega))
      rw [hidxs_eq] at hih
      have h10step : Steps image s 10 10 sN :=
        Steps.of_eq (Steps.trans h5step (Steps.trans st9 (Steps.trans st10
          (Steps.trans st11 (Steps.trans st12 st13))))) (by omega) (by omega)
      have hslot520_in : (0x2520#64 + BitVec.ofNat 64 (8 * i)).toNat = 0x2520 + 8 * i := by
        rw [arr_slot_toNat (n := 16) (by rw [show (0x2520#64 : Word).toNat = 0x2520 by decide]; unfold MEMORY_BYTES; omega) (by omega),
          show (0x2520#64 : Word).toNat = 0x2520 by decide]
      constructor
      · intro hpair
        obtain ⟨c', s', hc', hsteps', hpc', hreg', hmem', hcp'⟩ := hih.1 hpair
        refine ⟨10 + c', s', by omega,
          Steps.of_eq (Steps.trans h10step hsteps') (by omega) (by omega), hpc',
          fun r hr0 hr1 hr2 hr3 => (hreg' r hr0 hr1 hr2 hr3).trans (hsN_other r hr0 hr1 hr2 hr3),
          fun wa hwa => (hmem' wa hwa).trans (hsN_mem_ne wa (by intro heq; rw [heq, hslot520_in] at hwa; omega)),
          fun u hu => (hcp' u hu).trans (by rw [hsN_mem_2200 u hu])⟩
      · intro hnot
        obtain ⟨c', s', hc', hsteps', hpc', ha0', hreg', hmem'⟩ := hih.2 hnot
        refine ⟨10 + c', s', by omega,
          Steps.of_eq (Steps.trans h10step hsteps') (by omega) (by omega),
          hpc'.trans (hsN_other ra (by decide) (by decide) (by decide) (by decide)), ha0',
          fun r hra0 hr0 hr1 hr2 hr3 => (hreg' r hra0 hr0 hr1 hr2 hr3).trans (hsN_other r hr0 hr1 hr2 hr3),
          fun wa hwa => (hmem' wa hwa).trans (hsN_mem_ne wa (by intro heq; rw [heq, hslot520_in] at hwa; omega))⟩
    · -- prev >= cur -> fail at base + 180 returning 0x7FF#64!
      have hnot_pair : ¬ ((List.range k).map fun u => ((s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> sh).toNat).Pairwise (· < ·) := by
        intro hp
        rw [List.pairwise_iff_getElem] at hp
        have := hp (i - 1) i (by simp; omega) (by simp; omega) (by omega)
        simp only [List.getElem_map, List.getElem_range] at this
        exact hlt this
      constructor
      · intro hp; exact absurd hp hnot_pair
      · intro _
        have hult_f : BitVec.ult (s9.getReg t0) (s9.getReg t3) = false := by
          rw [h9_t0, h9_t3, BitVec.ult_eq_decide]; exact decide_eq_false hlt
        have st9 : Steps image s9 1 1 (((s.setReg t2 pGp).setReg t3 cur).setPC (base + 180#64)) :=
          (step_bgeu_taken hf9 hult_f).of_state_eq (by
            simp only [s9, pc_setPC', se13_144, setPC_setPC, add_word_const])
        have st45 : Steps image (((s.setReg t2 pGp).setReg t3 cur).setPC (base + 180#64)) 1 1
            ((((s.setReg t2 pGp).setReg t3 cur).setReg a0 0x7FF#64).setPC (base + 184#64)) :=
          (step_addi (codeAt_fetch_at hcode (i := 45) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
            rw [getReg_zero, se12_2047, BitVec.zero_add, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
        set sF := (((s.setReg t2 pGp).setReg t3 cur).setReg a0 0x7FF#64).setPC (s.getReg ra)
        have st46 : Steps image
            ((((s.setReg t2 pGp).setReg t3 cur).setReg a0 0x7FF#64).setPC (base + 184#64)) 1 1 sF :=
          (step_jalr (codeAt_fetch_at hcode (i := 46) (by rfl) (decode_jalr ..) rfl)).of_state_eq (by
            rw [setReg_zero, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
              getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
              mask_even_word _ hra, setPC_setPC])
        refine ⟨8, sF, by omega,
          Steps.of_eq (Steps.trans h5step (Steps.trans st9 (Steps.trans st45 st46))) (by omega) (by omega),
          rfl, by simp only [sF, getReg_setPC]; rw [getReg_setReg_eq (by decide)],
          fun r hra0 _ _ hr2 hr3 => by
            simp only [sF, getReg_setPC]
            rw [getReg_setReg_ne _ _ _ _ (Ne.symm hra0), getReg_setReg_ne _ _ _ _ (Ne.symm hr3),
              getReg_setReg_ne _ _ _ _ (Ne.symm hr2)],
          fun wa _ => by simp only [sF, getMem_setPC, getMem_setReg]⟩

/-- Inner loop of Phase B (`pc = base + 80`): compacts `OCT_AUX[i..n)` into `OCT_AUX[w..)` in-place. -/
private theorem procOctCount_phaseB_inner {image : Image} {base : Word} {n : Nat}
    (hcode : CodeAt image base procOctCount)
    (hn_le : n ≤ 16) :
    ∀ (rem : Nat), ∀ (i w m : Nat) (s : MachineState),
      i + rem = n →
      w ≤ i →
      m + rem < 2 ^ 30 →
      s.pc = base + 80#64 →
      s.getReg gp = 0x2000#64 →
      s.getReg t0 = BitVec.ofNat 64 n →
      s.getReg t2 = BitVec.ofNat 64 i →
      s.getReg t3 = BitVec.ofNat 64 w →
      s.getReg a0 = BitVec.ofNat 64 m →
      (∀ d < rem, (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + d)))).toNat < 2 ^ 30) →
      let tail := (List.range rem).map fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + d)))).toNat
      ∃ (c : Nat) (s' : MachineState),
        c ≤ 1 + 20 * rem ∧
        Steps image s c c s' ∧
        s'.pc = base + 164#64 ∧
        s'.getReg a0 = BitVec.ofNat 64 (m + (octStepList tail).1) ∧
        s'.getReg t3 = BitVec.ofNat 64 (w + (octStepList tail).2.length) ∧
        (∀ r : Reg, r ≠ a0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 → s'.getReg r = s.getReg r) ∧
        (∀ wa : Word, (wa.toNat < 0x2520 + 8 * w ∨ 0x2520 + 8 * n ≤ wa.toNat) → s'.getMem wa = s.getMem wa) ∧
        (∀ d (hd : d < (octStepList tail).2.length),
          s'.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (w + d))) = BitVec.ofNat 64 ((octStepList tail).2[d])) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i w m s hsum hwi hm_lt hpc hgp ht0 ht2 ht3 ha0 htail_lt
    cases rem with
    | zero =>
      have hi_eq : i = n := by omega
      subst i
      have hf20 : fetch image s = some (.base (.BGEU t2 t0 84#13)) :=
        codeAt_fetch_at hcode (i := 20) (by rfl) (decode_bgeu t2 t0 84#13 (by decide)) hpc
      have hult_f : BitVec.ult (s.getReg t2) (s.getReg t0) = false := by
        rw [ht2, ht0, BitVec.ult_eq_decide]; exact decide_eq_false (Nat.lt_irrefl _)
      have st20 : Steps image s 1 1 (s.setPC (base + 164#64)) :=
        (step_bgeu_taken hf20 hult_f).of_state_eq (by rw [hpc, se13_84, add_word_const])
      exact ⟨1, s.setPC (base + 164#64), by omega, st20, rfl,
        by simp [octStepList, ha0], by simp [octStepList, ht3],
        fun _ _ _ _ _ _ _ => getReg_setPC, fun _ _ => getMem_setPC,
        fun d hd => by simp [octStepList] at hd⟩
    | succ rem1 =>
      have hi_lt : i < n := by omega
      have hf20 : fetch image s = some (.base (.BGEU t2 t0 84#13)) :=
        codeAt_fetch_at hcode (i := 20) (by rfl) (decode_bgeu t2 t0 84#13 (by decide)) hpc
      have hult_t : BitVec.ult (s.getReg t2) (s.getReg t0) = true := by
        rw [ht2, ht0, BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact decide_eq_true hi_lt
      have st20 : Steps image s 1 1 (s.setPC (base + 84#64)) :=
        (step_bgeu_not_taken hf20 hult_t).of_state_eq (by rw [hpc, add_word_const])
      have st21 : Steps image (s.setPC (base + 84#64)) 1 1
          ((s.setReg t4 (BitVec.ofNat 64 (8 * i))).setPC (base + 88#64)) :=
        (step_slli (codeAt_fetch_at hcode (i := 21) (by rfl) (decode_slli ..) rfl)).of_state_eq (by
          rw [getReg_setPC, ht2, word_shl3 i (by omega), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      set pGp := (0x2000#64 : Word) + BitVec.ofNat 64 (8 * i)
      have st22 : Steps image ((s.setReg t4 (BitVec.ofNat 64 (8 * i))).setPC (base + 88#64)) 1 1
          ((s.setReg t4 pGp).setPC (base + 92#64)) :=
        (step_add (codeAt_fetch_at hcode (i := 22) (by rfl) (decode_add ..) rfl)).of_state_eq (by
          simp only [getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (by decide), hgp, getReg_setReg_eq (by decide),
            pc_setPC', setReg_setPC, setReg_setReg_same, setPC_setPC, add_word_const])
      have hslot520 : pGp + signExtend12 0x520#12 = 0x2520#64 + BitVec.ofNat 64 (8 * i) := by
        rw [se12_520]; exact gp_add_slot_520 (by omega)
      have haccI : accessValid (0x2520#64 + BitVec.ofNat 64 (8 * i)) 8 = true :=
        arr_slot_accessValid (n := 16) (by decide)
          (by rw [show (0x2520#64 : Word).toNat = 0x2520 by decide]; unfold MEMORY_BYTES; omega) (by omega)
      set x := s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * i))
      have hx_lt : x.toNat < 2 ^ 30 := by simpa [x] using htail_lt 0 (by omega)
      have st23 : Steps image ((s.setReg t4 pGp).setPC (base + 92#64)) 1 1
          (((s.setReg t4 pGp).setReg t5 x).setPC (base + 96#64)) :=
        (Asm.step_ld (codeAt_fetch_at hcode (i := 23) (by rfl) (decode_ld ..) rfl)
          (by rw [getReg_setPC, getReg_setReg_eq (by decide), hslot520]; exact haccI)).of_state_eq (by
          rw [getReg_setPC, getReg_setReg_eq (by decide), hslot520, getMem_setPC, getMem_setReg,
            pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      set s25 := (((s.setReg t4 pGp).setReg t5 x).setReg t6 (x &&& 1#64)).setPC (base + 100#64)
      have st24 : Steps image (((s.setReg t4 pGp).setReg t5 x).setPC (base + 96#64)) 1 1 s25 :=
        (step_andi (codeAt_fetch_at hcode (i := 24) (by rfl) (decode_andi ..) rfl)).of_state_eq (by
          rw [getReg_setPC, getReg_setReg_eq (by decide), signExtend12_one, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have h5step : Steps image s 5 5 s25 :=
        Steps.of_eq (Steps.trans st20 (Steps.trans st21 (Steps.trans st22 (Steps.trans st23 st24)))) (by omega) (by omega)
      -- Helper tail-step from write_parent (base + 140) with (m', i') back to loop_i (base + 80)
      have hwrite : ∀ (m' i' : Nat) (sW : MachineState),
          sW.pc = base + 140#64 →
          sW.getReg gp = 0x2000#64 →
          sW.getReg t5 = x →
          sW.getReg t3 = BitVec.ofNat 64 w →
          sW.getReg t2 = BitVec.ofNat 64 i' →
          sW.getReg a0 = BitVec.ofNat 64 m' →
          (∀ r, r ≠ a0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 → sW.getReg r = s.getReg r) →
          (∀ wa, sW.getMem wa = s.getMem wa) →
          ∃ sNext : MachineState,
            Steps image sW 6 6 sNext ∧
            sNext.pc = base + 80#64 ∧
            sNext.getReg a0 = BitVec.ofNat 64 m' ∧
            sNext.getReg t2 = BitVec.ofNat 64 i' ∧
            sNext.getReg t3 = BitVec.ofNat 64 (w + 1) ∧
            (∀ r, r ≠ a0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 → sNext.getReg r = s.getReg r) ∧
            sNext.getMem (0x2520#64 + BitVec.ofNat 64 (8 * w)) = BitVec.ofNat 64 (x.toNat / 2) ∧
            (∀ wa, wa ≠ 0x2520#64 + BitVec.ofNat 64 (8 * w) → sNext.getMem wa = s.getMem wa) := by
        intro m' i' sW hWpc hWgp hWt5 hWt3 hWt2 hWa0 hWreg hWmem
        have st35 : Steps image sW 1 1 ((sW.setReg t5 (BitVec.ofNat 64 (x.toNat / 2))).setPC (base + 144#64)) :=
          (step_srli (codeAt_fetch_at hcode (i := 35) (by rfl) (decode_srli ..) hWpc)).of_state_eq (by
            rw [hWt5, word_ushr1_toNat, hWpc, add_word_const])
        have st36 : Steps image ((sW.setReg t5 (BitVec.ofNat 64 (x.toNat / 2))).setPC (base + 144#64)) 1 1
            (((sW.setReg t5 (BitVec.ofNat 64 (x.toNat / 2))).setReg t4 (BitVec.ofNat 64 (8 * w))).setPC (base + 148#64)) :=
          (step_slli (codeAt_fetch_at hcode (i := 36) (by rfl) (decode_slli ..) rfl)).of_state_eq (by
            rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hWt3, word_shl3 w (by omega),
              pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
        set pW := (0x2000#64 : Word) + BitVec.ofNat 64 (8 * w)
        have st37 : Steps image
            (((sW.setReg t5 (BitVec.ofNat 64 (x.toNat / 2))).setReg t4 (BitVec.ofNat 64 (8 * w))).setPC (base + 148#64)) 1 1
            (((sW.setReg t5 (BitVec.ofNat 64 (x.toNat / 2))).setReg t4 pW).setPC (base + 152#64)) :=
          (step_add (codeAt_fetch_at hcode (i := 37) (by rfl) (decode_add ..) rfl)).of_state_eq (by
            simp only [getReg_setPC]
            rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hWgp,
              getReg_setReg_eq (by decide), pc_setPC', setReg_setPC, setReg_setReg_same, setPC_setPC, add_word_const])
        have hslotW : pW + signExtend12 0x520#12 = 0x2520#64 + BitVec.ofNat 64 (8 * w) := by
          rw [se12_520]; exact gp_add_slot_520 (by omega)
        have haccW : accessValid (0x2520#64 + BitVec.ofNat 64 (8 * w)) 8 = true :=
          arr_slot_accessValid (n := 16) (by decide)
            (by rw [show (0x2520#64 : Word).toNat = 0x2520 by decide]; unfold MEMORY_BYTES; omega) (by omega)
        set s38 := ((sW.setReg t5 (BitVec.ofNat 64 (x.toNat / 2))).setReg t4 pW).setMem
          (0x2520#64 + BitVec.ofNat 64 (8 * w)) (BitVec.ofNat 64 (x.toNat / 2))
        have st38 : Steps image (((sW.setReg t5 (BitVec.ofNat 64 (x.toNat / 2))).setReg t4 pW).setPC (base + 152#64))
            1 1 (s38.setPC (base + 156#64)) :=
          (Asm.step_sd (codeAt_fetch_at hcode (i := 38) (by rfl) (decode_sd ..) rfl)
            (by rw [getReg_setPC, getReg_setReg_eq (by decide), hslotW]; exact haccW)).of_state_eq (by
            simp only [getReg_setPC, pc_setPC', setMem_setPC, setPC_setPC, add_word_const]
            rw [getReg_setReg_eq (by decide), getReg_setReg_ne _ _ _ _ (by decide),
              getReg_setReg_eq (by decide), hslotW])
        have hw_add1 : BitVec.ofNat 64 w + 1#64 = BitVec.ofNat 64 (w + 1) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        have st39 : Steps image (s38.setPC (base + 156#64)) 1 1
            ((s38.setReg t3 (BitVec.ofNat 64 (w + 1))).setPC (base + 160#64)) :=
          (step_addi (codeAt_fetch_at hcode (i := 39) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
            simp only [s38, getReg_setPC, getReg_setMem, signExtend12_one, pc_setPC', setReg_setPC, setPC_setPC, add_word_const]
            rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hWt3, hw_add1])
        set sNext := (s38.setReg t3 (BitVec.ofNat 64 (w + 1))).setPC (base + 80#64)
        have st40 : Steps image ((s38.setReg t3 (BitVec.ofNat 64 (w + 1))).setPC (base + 160#64)) 1 1 sNext :=
          (step_jal (codeAt_fetch_at hcode (i := 40) (by rfl) (decode_jal zero 0x1FFFB0#21 (by decide)) rfl)).of_state_eq (by
            rw [setReg_zero, pc_setPC', se21_neg80, setPC_setPC]
            have hpc80 : base + 160#64 + (-80#64) = base + 80#64 := by
              rw [BitVec.add_assoc, show (160#64 : Word) + (-80#64) = 80#64 by decide]
            rw [hpc80])
        refine ⟨sNext, Steps.of_eq (Steps.trans st35 (Steps.trans st36 (Steps.trans st37
            (Steps.trans st38 (Steps.trans st39 st40))))) (by omega) (by omega), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [sNext, s38, getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setMem,
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hWa0]
        · simp only [sNext, s38, getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setMem,
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hWt2]
        · simp only [sNext, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
        · intro r hra0 hr2 hr3 hr4 hr5 hr6
          simp only [sNext, s38, getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr3), getReg_setMem,
            getReg_setReg_ne _ _ _ _ (Ne.symm hr4), getReg_setReg_ne _ _ _ _ (Ne.symm hr5)]
          exact hWreg r hra0 hr2 hr3 hr4 hr5 hr6
        · simp only [sNext, s38, getMem_setPC, getMem_setReg, getMem_setMem_eq]
        · intro wa hne; simp only [sNext, s38, getMem_setPC, getMem_setReg, getMem_setMem_ne hne, hWmem]
      -- Helper for need_auth path (base + 124 -> base + 140)
      have hneedAuth : ∀ (sA : MachineState),
          sA.pc = base + 124#64 →
          sA.getReg gp = 0x2000#64 →
          sA.getReg t5 = x →
          sA.getReg t3 = BitVec.ofNat 64 w →
          sA.getReg t2 = BitVec.ofNat 64 i →
          sA.getReg a0 = BitVec.ofNat 64 m →
          (∀ r, r ≠ a0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 → sA.getReg r = s.getReg r) →
          (∀ wa, sA.getMem wa = s.getMem wa) →
          ∃ sW : MachineState,
            Steps image sA 3 3 sW ∧
            sW.pc = base + 140#64 ∧
            sW.getReg gp = 0x2000#64 ∧
            sW.getReg t5 = x ∧
            sW.getReg t3 = BitVec.ofNat 64 w ∧
            sW.getReg t2 = BitVec.ofNat 64 (i + 1) ∧
            sW.getReg a0 = BitVec.ofNat 64 (m + 1) ∧
            (∀ r, r ≠ a0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 → sW.getReg r = s.getReg r) ∧
            (∀ wa, sW.getMem wa = s.getMem wa) := by
        intro sA hApc hAgp hAt5 hAt3 hAt2 hAa0 hAreg hAmem
        have hm1 : BitVec.ofNat 64 m + 1#64 = BitVec.ofNat 64 (m + 1) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        have st31 : Steps image sA 1 1 ((sA.setReg a0 (BitVec.ofNat 64 (m + 1))).setPC (base + 128#64)) :=
          (step_addi (codeAt_fetch_at hcode (i := 31) (by rfl) (decode_addi ..) hApc)).of_state_eq (by
            rw [hAa0, signExtend12_one, hm1, hApc, add_word_const])
        have st32 : Steps image ((sA.setReg a0 (BitVec.ofNat 64 (m + 1))).setPC (base + 128#64)) 1 1
            (((sA.setReg a0 (BitVec.ofNat 64 (m + 1))).setReg t2 (BitVec.ofNat 64 (i + 1))).setPC (base + 132#64)) :=
          (step_addi (codeAt_fetch_at hcode (i := 32) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
            rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hAt2, signExtend12_one, hi1,
              pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
        set sW := ((sA.setReg a0 (BitVec.ofNat 64 (m + 1))).setReg t2 (BitVec.ofNat 64 (i + 1))).setPC (base + 140#64)
        have st33 : Steps image
            (((sA.setReg a0 (BitVec.ofNat 64 (m + 1))).setReg t2 (BitVec.ofNat 64 (i + 1))).setPC (base + 132#64)) 1 1 sW :=
          (step_jal (codeAt_fetch_at hcode (i := 33) (by rfl) (decode_jal zero 8#21 (by decide)) rfl)).of_state_eq (by
            rw [setReg_zero, pc_setPC', se21_8, setPC_setPC, add_word_const])
        refine ⟨sW, Steps.of_eq (Steps.trans st31 (Steps.trans st32 st33)) (by omega) (by omega), rfl,
          by simp only [sW, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hAgp],
          by simp only [sW, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hAt5],
          by simp only [sW, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hAt3],
          by simp only [sW, getReg_setPC]; rw [getReg_setReg_eq (by decide)],
          by simp only [sW, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)],
          fun r hra0 hr2 hr3 hr4 hr5 hr6 => by
            simp only [sW, getReg_setPC]
            rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr2), getReg_setReg_ne _ _ _ _ (Ne.symm hra0)]
            exact hAreg r hra0 hr2 hr3 hr4 hr5 hr6,
          fun wa => by simp only [sW, getMem_setPC, getMem_setReg, hAmem]⟩
      -- Common helper to finish the auth-needed branch (advancing i -> i+1, m -> m+1)
      have hfinishAuth : ∀ (cPre : Nat) (sA : MachineState),
          cPre ≤ 11 →
          Steps image s cPre cPre sA →
          sA.pc = base + 124#64 →
          sA.getReg gp = 0x2000#64 →
          sA.getReg t5 = x →
          sA.getReg t3 = BitVec.ofNat 64 w →
          sA.getReg t2 = BitVec.ofNat 64 i →
          sA.getReg a0 = BitVec.ofNat 64 m →
          (∀ r, r ≠ a0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 → sA.getReg r = s.getReg r) →
          (∀ wa, sA.getMem wa = s.getMem wa) →
          (∀ hrem : rem1 > 0, ¬ (x.toNat % 2 = 0 ∧ (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + 1)))).toNat = x.toNat + 1)) →
          let tail := (List.range (rem1 + 1)).map fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + d)))).toNat
          ∃ (c : Nat) (s' : MachineState),
            c ≤ 1 + 20 * (rem1 + 1) ∧
            Steps image s c c s' ∧
            s'.pc = base + 164#64 ∧
            s'.getReg a0 = BitVec.ofNat 64 (m + (octStepList tail).1) ∧
            s'.getReg t3 = BitVec.ofNat 64 (w + (octStepList tail).2.length) ∧
            (∀ r : Reg, r ≠ a0 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 → s'.getReg r = s.getReg r) ∧
            (∀ wa : Word, (wa.toNat < 0x2520 + 8 * w ∨ 0x2520 + 8 * n ≤ wa.toNat) → s'.getMem wa = s.getMem wa) ∧
            (∀ d (hd : d < (octStepList tail).2.length),
              s'.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (w + d))) = BitVec.ofNat 64 ((octStepList tail).2[d])) := by
        intro cPre sA hcPre hPre hApc hAgp hAt5 hAt3 hAt2 hAa0 hAreg hAmem hnoSib
        obtain ⟨sW, hstW, hWpc, hWgp, hWt5, hWt3, hWt2, hWa0, hWreg, hWmem⟩ :=
          hneedAuth sA hApc hAgp hAt5 hAt3 hAt2 hAa0 hAreg hAmem
        obtain ⟨sNext, hstN, hNpc, hNa0, hNt2, hNt3, hNreg, hNmemW, hNmemNe⟩ :=
          hwrite (m + 1) (i + 1) sW hWpc hWgp hWt5 hWt3 hWt2 hWa0 hWreg hWmem
        have htail_next : ∀ d < rem1,
            sNext.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + 1 + d))) =
            s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + 1 + d))) := fun d hd =>
          hNmemNe _ (arr_slot_ne (n := 16) (by rw [show (0x2520#64 : Word).toNat = 0x2520 by decide]; unfold MEMORY_BYTES; omega) (by omega) (by omega) (by omega))
        obtain ⟨c', s', hc', hsteps', hpc', ha0', ht3', hreg', hmem', haux'⟩ :=
          ih rem1 (by omega) (i + 1) (w + 1) (m + 1) sNext (by omega) (by omega) (by omega) hNpc
            ((hNreg gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgp)
            ((hNreg t0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht0)
            hNt2 hNt3 hNa0
            (fun d hd => by rw [htail_next d hd, show i + 1 + d = i + (d + 1) by omega]; exact htail_lt (d + 1) (by omega))
        have htail_eq :
            (List.range rem1).map (fun d => (sNext.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + 1 + d)))).toNat) =
            (List.range rem1).map (fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + (d + 1))))).toNat) := by
          apply List.map_congr_left; intro d hd; rw [List.mem_range] at hd
          rw [htail_next d hd]; exact congrArg BitVec.toNat (congrArg s.getMem (congrArg (0x2520#64 + ·) (congrArg (BitVec.ofNat 64) (by omega))))
        have hoct_eq : octStepList ((List.range (rem1 + 1)).map fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + d)))).toNat) =
            let p := octStepList ((List.range rem1).map fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + (d + 1))))).toNat)
            (p.1 + 1, (x.toNat / 2) :: p.2) := by
          cases rem1 with
          | zero => simp [octStepList, x]
          | succ rem2 =>
            have hdecomp : (List.range (rem2 + 2)).map (fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + d)))).toNat) =
                x.toNat :: (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + 1)))).toNat ::
                (List.range rem2).map (fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + (d + 2))))).toNat) := by
              rw [List.range_succ_eq_map, List.map_cons, List.map_map,
                List.range_succ_eq_map, List.map_cons, List.map_map]
              simp only [Function.comp_def, Nat.add_zero, x]
            have hdecomp1 : (List.range (rem2 + 1)).map (fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + (d + 1))))).toNat) =
                (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + 1)))).toNat ::
                (List.range rem2).map (fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + (d + 2))))).toNat) := by
              rw [List.range_succ_eq_map, List.map_cons, List.map_map]
              simp only [Function.comp_def]
            rw [hdecomp, hdecomp1, octStepList, if_neg (hnoSib (by omega))]
        rw [htail_eq] at ha0' ht3' haux'
        have hslotW_to : (0x2520#64 + BitVec.ofNat 64 (8 * w)).toNat = 0x2520 + 8 * w := by
          rw [arr_slot_toNat (n := 16) (by rw [show (0x2520#64 : Word).toNat = 0x2520 by decide]; unfold MEMORY_BYTES; omega) (by omega),
            show (0x2520#64 : Word).toNat = 0x2520 by decide]
        refine ⟨cPre + 9 + c', s', by omega,
          Steps.of_eq (Steps.trans hPre (Steps.trans hstW (Steps.trans hstN hsteps'))) (by omega) (by omega),
          hpc', ?_, ?_,
          fun r hra0 hr2 hr3 hr4 hr5 hr6 => (hreg' r hra0 hr2 hr3 hr4 hr5 hr6).trans (hNreg r hra0 hr2 hr3 hr4 hr5 hr6),
          fun wa hwa => (hmem' wa (by rcases hwa with h | h; exact Or.inl (by omega); exact Or.inr h)).trans
            (hNmemNe wa (by intro heq; rw [heq, hslotW_to] at hwa; omega)), ?_⟩
        · rw [ha0', hoct_eq]; dsimp only; exact congrArg (BitVec.ofNat 64) (by omega)
        · rw [ht3', hoct_eq]; simp only [List.length_cons]; exact congrArg (BitVec.ofNat 64) (by omega)
        · intro d hd
          simp only [hoct_eq] at hd ⊢
          cases d with
          | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            rw [hmem' _ (Or.inl (by rw [hslotW_to]; omega)), hNmemW]
          | succ d' =>
            simp only [List.getElem_cons_succ]
            have hadd : w + (d' + 1) = w + 1 + d' := by omega
            rw [hadd]; exact haux' d' (by simp only [List.length_cons] at hd; omega)
      -- Now dispatch on x % 2, rem1 = 0, and y == x + 1!
      have hf25 : fetch image s25 = some (.base (.BNE t6 zero 24#13)) :=
        codeAt_fetch_at hcode (i := 25) (by rfl) (decode_bne t6 zero 24#13 (by decide)) rfl
      have h25_t6 : s25.getReg t6 = x &&& 1#64 := by
        simp only [s25, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
      have hs25_other : ∀ r, r ≠ t4 → r ≠ t5 → r ≠ t6 → s25.getReg r = s.getReg r := by
        intro r hr4 hr5 hr6; simp only [s25, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr6), getReg_setReg_ne _ _ _ _ (Ne.symm hr5),
          getReg_setReg_ne _ _ _ _ (Ne.symm hr4)]
      have hs25_mem : ∀ wa, s25.getMem wa = s.getMem wa := fun wa => by
        simp only [s25, getMem_setPC, getMem_setReg]
      by_cases hx_even : x.toNat % 2 = 0
      · -- x is even: insn 25 not taken
        have st25 : Steps image s25 1 1 ((((s.setReg t4 pGp).setReg t5 x).setReg t6 (x &&& 1#64)).setPC (base + 104#64)) :=
          (step_bne_not_taken hf25 (by rw [h25_t6, getReg_zero, (word_and1_eq_zero_iff x).mpr hx_even])).of_state_eq (by
            simp only [s25, pc_setPC', setPC_setPC, add_word_const])
        have hi_add1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        set s27 := (((s.setReg t4 pGp).setReg t5 x).setReg t6 (BitVec.ofNat 64 (i + 1))).setPC (base + 108#64)
        have st26 : Steps image ((((s.setReg t4 pGp).setReg t5 x).setReg t6 (x &&& 1#64)).setPC (base + 104#64)) 1 1 s27 :=
          (step_addi (codeAt_fetch_at hcode (i := 26) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
            simp only [getReg_setPC, signExtend12_one, pc_setPC', setReg_setPC, setPC_setPC, add_word_const]
            rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
              getReg_setReg_ne _ _ _ _ (by decide), ht2, hi_add1, setReg_setReg_same])
        have hf27 : fetch image s27 = some (.base (.BGEU t6 t0 16#13)) :=
          codeAt_fetch_at hcode (i := 27) (by rfl) (decode_bgeu t6 t0 16#13 (by decide)) rfl
        have h27_t6 : s27.getReg t6 = BitVec.ofNat 64 (i + 1) := by
          simp only [s27, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
        have h27_t0 : s27.getReg t0 = BitVec.ofNat 64 n := by
          simp only [s27, getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), ht0]
        by_cases hrem0 : rem1 = 0
        · -- i + 1 = n -> branch taken to need_auth (base + 124)
          have hult_f : BitVec.ult (s27.getReg t6) (s27.getReg t0) = false := by
            rw [h27_t6, h27_t0, BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            exact decide_eq_false (by omega)
          set sA := (((s.setReg t4 pGp).setReg t5 x).setReg t6 (BitVec.ofNat 64 (i + 1))).setPC (base + 124#64)
          have st27 : Steps image s27 1 1 sA :=
            (step_bgeu_taken hf27 hult_f).of_state_eq (by
              simp only [s27, sA, pc_setPC', se13_16, setPC_setPC, add_word_const, Nat.reduceAdd])
          exact hfinishAuth 8 sA (by omega)
            (Steps.of_eq (Steps.trans h5step (Steps.trans st25 (Steps.trans st26 st27))) (by omega) (by omega)) rfl
            (by simp only [sA, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hgp])
            (by simp only [sA, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)])
            (by simp only [sA, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht3])
            (by simp only [sA, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht2])
            (by simp only [sA, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ha0])
            (fun r _ _ _ hr4 hr5 hr6 => by
              simp only [sA, getReg_setPC]
              rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr6), getReg_setReg_ne _ _ _ _ (Ne.symm hr5),
                getReg_setReg_ne _ _ _ _ (Ne.symm hr4)])
            (fun wa => by simp only [sA, getMem_setPC, getMem_setReg])
            (fun hpos => by omega)
        · -- i + 1 < n -> load y = OCT_AUX[i+1], check (y ^ 1) == x
          have hult_t27 : BitVec.ult (s27.getReg t6) (s27.getReg t0) = true := by
            rw [h27_t6, h27_t0, BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            exact decide_eq_true (by omega)
          have st27 : Steps image s27 1 1 ((((s.setReg t4 pGp).setReg t5 x).setReg t6 (BitVec.ofNat 64 (i + 1))).setPC (base + 112#64)) :=
            (step_bgeu_not_taken hf27 hult_t27).of_state_eq (by
              simp only [s27, pc_setPC', setPC_setPC, add_word_const])
          have hslot528 : pGp + signExtend12 0x528#12 = 0x2520#64 + BitVec.ofNat 64 (8 * (i + 1)) := by
            rw [se12_528]; exact gp_add_slot_528 (by omega)
          have haccI1 : accessValid (0x2520#64 + BitVec.ofNat 64 (8 * (i + 1))) 8 = true :=
            arr_slot_accessValid (n := 16) (by decide)
              (by rw [show (0x2520#64 : Word).toNat = 0x2520 by decide]; unfold MEMORY_BYTES; omega) (by omega)
          set y := s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + 1)))
          have st28 : Steps image ((((s.setReg t4 pGp).setReg t5 x).setReg t6 (BitVec.ofNat 64 (i + 1))).setPC (base + 112#64)) 1 1
              ((((s.setReg t4 pGp).setReg t5 x).setReg t6 y).setPC (base + 116#64)) :=
            (Asm.step_ld (codeAt_fetch_at hcode (i := 28) (by rfl) (decode_ld ..) rfl)
              (by simp only [getReg_setPC]
                  rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
                    getReg_setReg_eq (by decide), hslot528]; exact haccI1)).of_state_eq (by
              simp only [getReg_setPC, getMem_setPC, getMem_setReg, pc_setPC', setReg_setPC, setPC_setPC, add_word_const]
              rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setReg_eq (by decide), hslot528, setReg_setReg_same])
          set s30 := (((s.setReg t4 pGp).setReg t5 x).setReg t6 (y ^^^ 1#64)).setPC (base + 120#64)
          have st29 : Steps image ((((s.setReg t4 pGp).setReg t5 x).setReg t6 y).setPC (base + 116#64)) 1 1 s30 :=
            (step_xori (codeAt_fetch_at hcode (i := 29) (by rfl) (decode_xori ..) rfl)).of_state_eq (by
              rw [getReg_setPC, getReg_setReg_eq (by decide), signExtend12_one,
                pc_setPC', setReg_setPC, setReg_setReg_same, setPC_setPC, add_word_const])
          have hf30 : fetch image s30 = some (.base (.BEQ t6 t5 16#13)) :=
            codeAt_fetch_at hcode (i := 30) (by rfl) (decode_beq t6 t5 16#13 (by decide)) rfl
          have h30_t6 : s30.getReg t6 = y ^^^ 1#64 := by
            simp only [s30, getReg_setPC]; rw [getReg_setReg_eq (by decide)]
          have h30_t5 : s30.getReg t5 = x := by
            simp only [s30, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
          have h10step : Steps image s 10 10 s30 :=
            Steps.of_eq (Steps.trans h5step (Steps.trans st25 (Steps.trans st26
              (Steps.trans st27 (Steps.trans st28 st29))))) (by omega) (by omega)
          by_cases hsib : y.toNat = x.toNat + 1
          · -- Sibling merge! Jump to insn 34 (+136): i += 2, write_parent
            have hxor : s30.getReg t6 = s30.getReg t5 := by
              rw [h30_t6, h30_t5]; exact (word_xor1_eq_iff_add1 hx_even (by omega)).mpr hsib
            have st30 : Steps image s30 1 1 ((((s.setReg t4 pGp).setReg t5 x).setReg t6 (y ^^^ 1#64)).setPC (base + 136#64)) :=
              (step_beq_taken hf30 hxor).of_state_eq (by
                simp only [s30, pc_setPC', se13_16, setPC_setPC, add_word_const])
            have hi_add2 : BitVec.ofNat 64 i + 2#64 = BitVec.ofNat 64 (i + 2) := by
              rw [show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
            set sW := ((((s.setReg t4 pGp).setReg t5 x).setReg t6 (y ^^^ 1#64)).setReg t2 (BitVec.ofNat 64 (i + 2))).setPC (base + 140#64)
            have st34 : Steps image ((((s.setReg t4 pGp).setReg t5 x).setReg t6 (y ^^^ 1#64)).setPC (base + 136#64)) 1 1 sW :=
              (step_addi (codeAt_fetch_at hcode (i := 34) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
                simp only [getReg_setPC, show signExtend12 2#12 = 2#64 by decide, pc_setPC', setReg_setPC, setPC_setPC, add_word_const]
                rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
                  getReg_setReg_ne _ _ _ _ (by decide), ht2, hi_add2])
            obtain ⟨sNext, hstN, hNpc, hNa0, hNt2, hNt3, hNreg, hNmemW, hNmemNe⟩ :=
              hwrite m (i + 2) sW rfl
                (by simp only [sW, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hgp])
                (by simp only [sW, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)])
                (by simp only [sW, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht3])
                (by simp only [sW, getReg_setPC]; rw [getReg_setReg_eq (by decide)])
                (by simp only [sW, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ha0])
                (fun r _ hr2 _ hr4 hr5 hr6 => by
                  simp only [sW, getReg_setPC]
                  rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr2), getReg_setReg_ne _ _ _ _ (Ne.symm hr6),
                    getReg_setReg_ne _ _ _ _ (Ne.symm hr5), getReg_setReg_ne _ _ _ _ (Ne.symm hr4)])
                (fun wa => by simp only [sW, getMem_setPC, getMem_setReg])
            have htail_next : ∀ d < rem1 - 1,
                sNext.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + 2 + d))) =
                s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + 2 + d))) := fun d hd =>
              hNmemNe _ (arr_slot_ne (n := 16) (by rw [show (0x2520#64 : Word).toNat = 0x2520 by decide]; unfold MEMORY_BYTES; omega) (by omega) (by omega) (by omega))
            obtain ⟨c', s', hc', hsteps', hpc', ha0', ht3', hreg', hmem', haux'⟩ :=
              ih (rem1 - 1) (by omega) (i + 2) (w + 1) m sNext (by omega) (by omega) (by omega) hNpc
                ((hNreg gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgp)
                ((hNreg t0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht0)
                hNt2 hNt3 hNa0
                (fun d hd => by rw [htail_next d hd, show i + 2 + d = i + (d + 2) by omega]; exact htail_lt (d + 2) (by omega))
            have htail_eq :
                (List.range (rem1 - 1)).map (fun d => (sNext.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + 2 + d)))).toNat) =
                (List.range (rem1 - 1)).map (fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + (d + 2))))).toNat) := by
              apply List.map_congr_left; intro d hd; rw [List.mem_range] at hd
              rw [htail_next d hd]; exact congrArg BitVec.toNat (congrArg s.getMem (congrArg (0x2520#64 + ·) (congrArg (BitVec.ofNat 64) (by omega))))
            have hoct_eq : octStepList ((List.range (rem1 + 1)).map fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + d)))).toNat) =
                let p := octStepList ((List.range (rem1 - 1)).map fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + (d + 2))))).toNat)
                (p.1, (x.toNat / 2) :: p.2) := by
              cases rem1 with
              | zero => omega
              | succ rem2 =>
                have hdecomp : (List.range (rem2 + 2)).map (fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + d)))).toNat) =
                    x.toNat :: y.toNat ::
                    (List.range rem2).map (fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (i + (d + 2))))).toNat) := by
                  rw [List.range_succ_eq_map, List.map_cons, List.map_map,
                    List.range_succ_eq_map, List.map_cons, List.map_map]
                  simp only [Function.comp_def, Nat.add_zero, x, y]
                simp only [Nat.add_sub_cancel]
                rw [hdecomp, octStepList, if_pos ⟨hx_even, hsib⟩]
            rw [htail_eq] at ha0' ht3' haux'
            have hslotW_to : (0x2520#64 + BitVec.ofNat 64 (8 * w)).toNat = 0x2520 + 8 * w := by
              rw [arr_slot_toNat (n := 16) (by rw [show (0x2520#64 : Word).toNat = 0x2520 by decide]; unfold MEMORY_BYTES; omega) (by omega),
                show (0x2520#64 : Word).toNat = 0x2520 by decide]
            refine ⟨18 + c', s', by omega,
              Steps.of_eq (Steps.trans h10step (Steps.trans st30 (Steps.trans st34 (Steps.trans hstN hsteps')))) (by omega) (by omega),
              hpc', ?_, ?_,
              fun r hra0 hr2 hr3 hr4 hr5 hr6 => (hreg' r hra0 hr2 hr3 hr4 hr5 hr6).trans (hNreg r hra0 hr2 hr3 hr4 hr5 hr6),
              fun wa hwa => (hmem' wa (by rcases hwa with h | h; exact Or.inl (by omega); exact Or.inr h)).trans
                (hNmemNe wa (by intro heq; rw [heq, hslotW_to] at hwa; omega)), ?_⟩
            · rw [ha0', hoct_eq]
            · rw [ht3', hoct_eq]; simp only [List.length_cons]; exact congrArg (BitVec.ofNat 64) (by omega)
            · intro d hd
              simp only [hoct_eq] at hd ⊢
              cases d with
              | zero =>
                simp only [Nat.add_zero, List.getElem_cons_zero]
                rw [hmem' _ (Or.inl (by rw [hslotW_to]; omega)), hNmemW]
              | succ d' =>
                simp only [List.getElem_cons_succ]
                have hadd : w + (d' + 1) = w + 1 + d' := by omega
                rw [hadd]; exact haux' d' (by simp only [List.length_cons] at hd; omega)
          · -- Not sibling -> fall through insn 30 to base + 124 (need_auth)!
            have hxor_ne : s30.getReg t6 ≠ s30.getReg t5 := by
              rw [h30_t6, h30_t5]; intro h; exact hsib ((word_xor1_eq_iff_add1 hx_even (by omega)).mp h)
            set sA := (((s.setReg t4 pGp).setReg t5 x).setReg t6 (y ^^^ 1#64)).setPC (base + 124#64)
            have st30 : Steps image s30 1 1 sA :=
              (step_beq_not_taken hf30 hxor_ne).of_state_eq (by
                simp only [s30, sA, pc_setPC', setPC_setPC, add_word_const, Nat.reduceAdd])
            exact hfinishAuth 11 sA (by omega)
              (Steps.of_eq (Steps.trans h10step st30) (by omega) (by omega)) rfl
              (by simp only [sA, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hgp])
              (by simp only [sA, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)])
              (by simp only [sA, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht3])
              (by simp only [sA, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht2])
              (by simp only [sA, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ha0])
              (fun r _ _ _ hr4 hr5 hr6 => by
                simp only [sA, getReg_setPC]
                rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr6), getReg_setReg_ne _ _ _ _ (Ne.symm hr5),
                  getReg_setReg_ne _ _ _ _ (Ne.symm hr4)])
              (fun wa => by simp only [sA, getMem_setPC, getMem_setReg])
              (fun _ h => hsib h.2)
      · -- x is odd -> branch taken at insn 25 to base + 124 (need_auth)!
        have hne_z : s25.getReg t6 ≠ s25.getReg zero := by
          rw [h25_t6, getReg_zero]; intro h; exact hx_even ((word_and1_eq_zero_iff x).mp h)
        set sA := (((s.setReg t4 pGp).setReg t5 x).setReg t6 (x &&& 1#64)).setPC (base + 124#64)
        have st25 : Steps image s25 1 1 sA :=
          (step_bne_taken hf25 hne_z).of_state_eq (by
            simp only [s25, sA, pc_setPC', se13_24, setPC_setPC, add_word_const, Nat.reduceAdd])
        exact hfinishAuth 6 sA (by omega)
          (Steps.of_eq (Steps.trans h5step st25) (by omega) (by omega)) rfl
          (by simp only [sA, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hgp])
          (by simp only [sA, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)])
          (by simp only [sA, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht3])
          (by simp only [sA, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht2])
          (by simp only [sA, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ha0])
          (fun r _ _ _ hr4 hr5 hr6 => by
            simp only [sA, getReg_setPC]
            rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr6), getReg_setReg_ne _ _ _ _ (Ne.symm hr5),
              getReg_setReg_ne _ _ _ _ (Ne.symm hr4)])
          (fun wa => by simp only [sA, getMem_setPC, getMem_setReg])
          (fun _ h => hx_even h.1)

/-- Outer loop of Phase B (`pc = base + 68`): executes `remLvl` Octopus compaction levels. -/
private theorem procOctCount_phaseB_outer {image : Image} {base : Word}
    (hcode : CodeAt image base procOctCount) :
    ∀ (remLvl n m : Nat) (s : MachineState),
      n ≤ 16 →
      remLvl ≤ 24 →
      m + remLvl * n < 2 ^ 30 →
      s.pc = base + 68#64 →
      s.getReg gp = 0x2000#64 →
      s.getReg t0 = BitVec.ofNat 64 n →
      s.getReg t1 = BitVec.ofNat 64 remLvl →
      s.getReg a0 = BitVec.ofNat 64 m →
      (s.getReg ra).toNat % 2 = 0 →
      (∀ d < n, (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * d))).toNat < 2 ^ 30) →
      let xs := (List.range n).map fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * d))).toNat
      ∃ (c : Nat) (s' : MachineState),
        c ≤ 2 + remLvl * (7 + 20 * 16) ∧
        Steps image s c c s' ∧
        s'.pc = s.getReg ra ∧
        s'.getReg a0 = BitVec.ofNat 64 (m + octCountList remLvl xs) ∧
        (∀ r : Reg, r ≠ a0 → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 → s'.getReg r = s.getReg r) ∧
        (∀ wa : Word, (wa.toNat < 0x2520 ∨ 0x2520 + 8 * n ≤ wa.toNat) → s'.getMem wa = s.getMem wa) := by
  intro remLvl
  induction remLvl with
  | zero =>
    intro n m s _ _ _ hpc _ _ ht1 ha0 hra _
    have hf17 : fetch image s = some (.base (.BEQ t1 zero 108#13)) :=
      codeAt_fetch_at hcode (i := 17) (by rfl) (decode_beq t1 zero 108#13 (by decide)) hpc
    have st17 : Steps image s 1 1 (s.setPC (base + 176#64)) :=
      (step_beq_taken hf17 (by rw [ht1, getReg_zero])).of_state_eq (by rw [hpc, se13_108, add_word_const])
    have st44 : Steps image (s.setPC (base + 176#64)) 1 1 (s.setPC (s.getReg ra)) :=
      (step_jalr (codeAt_fetch_at hcode (i := 44) (by rfl) (decode_jalr ..) rfl)).of_state_eq (by
        rw [setReg_zero, getReg_setPC, mask_even_word _ hra, setPC_setPC])
    exact ⟨2, s.setPC (s.getReg ra), by omega,
      Steps.of_eq (Steps.trans st17 st44) (by omega) (by omega), rfl,
      by simp [octCountList, ha0], fun _ _ _ _ _ _ _ _ _ => getReg_setPC, fun _ _ => getMem_setPC⟩
  | succ lvl ih =>
    intro n m s hn_le hlvl_le hm_lt hpc hgp ht0 ht1 ha0 hra hxs_lt
    have hf17 : fetch image s = some (.base (.BEQ t1 zero 108#13)) :=
      codeAt_fetch_at hcode (i := 17) (by rfl) (decode_beq t1 zero 108#13 (by decide)) hpc
    have hne : s.getReg t1 ≠ s.getReg zero := by
      rw [ht1, getReg_zero]; intro heq; have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : Word).toNat = 0 by decide] at ht; omega
    have st17 : Steps image s 1 1 (s.setPC (base + 72#64)) :=
      (step_beq_not_taken hf17 hne).of_state_eq (by rw [hpc, add_word_const])
    have st18 : Steps image (s.setPC (base + 72#64)) 1 1 ((s.setReg t2 0#64).setPC (base + 76#64)) :=
      (step_addi (codeAt_fetch_at hcode (i := 18) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        rw [getReg_zero, signExtend12_zero, BitVec.zero_add, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    set s20 := ((s.setReg t2 0#64).setReg t3 0#64).setPC (base + 80#64)
    have st19 : Steps image ((s.setReg t2 0#64).setPC (base + 76#64)) 1 1 s20 :=
      (step_addi (codeAt_fetch_at hcode (i := 19) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        rw [getReg_zero, signExtend12_zero, BitVec.zero_add, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    have hs20_other : ∀ r, r ≠ t2 → r ≠ t3 → s20.getReg r = s.getReg r := by
      intro r hr2 hr3; simp only [s20, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr3), getReg_setReg_ne _ _ _ _ (Ne.symm hr2)]
    have hs20_mem : ∀ wa, s20.getMem wa = s.getMem wa := fun wa => by
      simp only [s20, getMem_setPC, getMem_setReg]
    have hm_n : m + n < 2 ^ 30 := by
      have : (lvl + 1) * n = n + lvl * n := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega
    obtain ⟨cIn, s1, hcIn, hstepsIn, hpc1, ha01, ht31, hreg1, hmem1, haux1⟩ :=
      procOctCount_phaseB_inner hcode hn_le n 0 0 m s20 (by omega) (le_refl _) hm_n rfl
        ((hs20_other gp (by decide) (by decide)).trans hgp)
        ((hs20_other t0 (by decide) (by decide)).trans ht0)
        (by simp only [s20, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)])
        (by simp only [s20, getReg_setPC]; rw [getReg_setReg_eq (by decide)])
        ((hs20_other a0 (by decide) (by decide)).trans ha0)
        (fun d hd => by simp only [Nat.zero_add, hs20_mem]; exact hxs_lt d hd)
    set xs := (List.range n).map fun d => (s.getMem (0x2520#64 + BitVec.ofNat 64 (8 * d))).toNat
    have htail_eq : (List.range n).map (fun d => (s20.getMem (0x2520#64 + BitVec.ofNat 64 (8 * (0 + d)))).toNat) = xs := by
      simp only [Nat.zero_add, hs20_mem, xs]
    rw [htail_eq] at ha01 ht31 haux1
    set n' := (octStepList xs).2.length
    set m' := m + (octStepList xs).1
    have hn'_le : n' ≤ n := by simpa [xs, n'] using octStepList_length_le xs
    have hm1_le : (octStepList xs).1 ≤ n := by simpa [xs] using octStepList_auth_le xs
    have st41 : Steps image s1 1 1 ((s1.setReg t0 (BitVec.ofNat 64 n')).setPC (base + 168#64)) :=
      (step_addi (codeAt_fetch_at hcode (i := 41) (by rfl) (decode_addi ..) hpc1)).of_state_eq (by
        rw [ht31, Nat.zero_add, signExtend12_zero, BitVec.add_zero, hpc1, add_word_const])
    have hlvl_sub : BitVec.ofNat 64 (lvl + 1) + (-1#64) = BitVec.ofNat 64 lvl := word_pred_ofNat (by omega)
    have h1_t1 : s1.getReg t1 = BitVec.ofNat 64 (lvl + 1) :=
      (hreg1 t1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hs20_other t1 (by decide) (by decide)).trans ht1)
    have st42 : Steps image ((s1.setReg t0 (BitVec.ofNat 64 n')).setPC (base + 168#64)) 1 1
        (((s1.setReg t0 (BitVec.ofNat 64 n')).setReg t1 (BitVec.ofNat 64 lvl)).setPC (base + 172#64)) :=
      (step_addi (codeAt_fetch_at hcode (i := 42) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), h1_t1, signExtend12_neg1, hlvl_sub,
          pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    set sN := ((s1.setReg t0 (BitVec.ofNat 64 n')).setReg t1 (BitVec.ofNat 64 lvl)).setPC (base + 68#64)
    have st43 : Steps image (((s1.setReg t0 (BitVec.ofNat 64 n')).setReg t1 (BitVec.ofNat 64 lvl)).setPC (base + 172#64)) 1 1 sN :=
      (step_jal (codeAt_fetch_at hcode (i := 43) (by rfl) (decode_jal zero 0x1FFF98#21 (by decide)) rfl)).of_state_eq (by
        rw [setReg_zero, pc_setPC', se21_neg104, setPC_setPC]
        have hpc68 : base + 172#64 + (-104#64) = base + 68#64 := by
          rw [BitVec.add_assoc, show (172#64 : Word) + (-104#64) = 68#64 by decide]
        rw [hpc68])
    have hsN_other : ∀ r, r ≠ t0 → r ≠ t1 → sN.getReg r = s1.getReg r := by
      intro r hr0 hr1; simp only [sN, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr1), getReg_setReg_ne _ _ _ _ (Ne.symm hr0)]
    have hsN_mem : ∀ wa, sN.getMem wa = s1.getMem wa := fun wa => by
      simp only [sN, getMem_setPC, getMem_setReg]
    have hps_lt : ∀ d (hd : d < n'), (octStepList xs).2[d] < 2 ^ 30 := fun d hd =>
      octStepList_lt_bound (2 ^ 30) xs (fun u hu => by
        simp only [xs, List.mem_map, List.mem_range] at hu
        rcases hu with ⟨j, hj, rfl⟩; exact hxs_lt j hj) _ (List.getElem_mem hd)
    have hxs'_eq : (List.range n').map (fun d => (sN.getMem (0x2520#64 + BitVec.ofNat 64 (8 * d))).toNat) = (octStepList xs).2 := by
      apply List.ext_getElem (by simp [n'])
      intro d h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, hsN_mem]
      have ha := haux1 d h1; simp only [Nat.zero_add] at ha
      rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (hps_lt d h1) (by decide))]
    have hm'_lt : m' + lvl * n' < 2 ^ 30 := by
      have hmul : lvl * n' ≤ lvl * n := Nat.mul_le_mul_left lvl hn'_le
      have hdist : (lvl + 1) * n = n + lvl * n := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega
    obtain ⟨c', s', hc', hsteps', hpc', ha0', hreg', hmem'⟩ := ih n' m' sN (by omega) (by omega) hm'_lt rfl
      ((hsN_other gp (by decide) (by decide)).trans
        ((hreg1 gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hs20_other gp (by decide) (by decide)).trans hgp)))
      (by simp only [sN, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)])
      (by simp only [sN, getReg_setPC]; rw [getReg_setReg_eq (by decide)])
      ((hsN_other a0 (by decide) (by decide)).trans ha01)
      (by rw [hsN_other ra (by decide) (by decide),
            hreg1 ra (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs20_other ra (by decide) (by decide)]; exact hra)
      (fun d hd => by
        rw [hsN_mem]
        have ha := haux1 d hd; simp only [Nat.zero_add] at ha
        rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (hps_lt d hd) (by decide))]
        exact hps_lt d hd)
    rw [hxs'_eq] at ha0'
    have hcyc_le : 3 + cIn + 3 + c' ≤ 2 + (lvl + 1) * (7 + 20 * 16) := by
      have hdist : (lvl + 1) * (7 + 20 * 16) = lvl * (7 + 20 * 16) + (7 + 20 * 16) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    refine ⟨3 + cIn + 3 + c', s', hcyc_le,
      Steps.of_eq (Steps.trans st17 (Steps.trans st18 (Steps.trans st19
        (Steps.trans hstepsIn (Steps.trans st41 (Steps.trans st42 (Steps.trans st43 hsteps')))))))
        (by omega) (by omega),
      hpc'.trans ((hsN_other ra (by decide) (by decide)).trans
        ((hreg1 ra (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (hs20_other ra (by decide) (by decide)))),
      by rw [ha0']; simp only [octCountList, m', Nat.add_assoc],
      fun r hra0 hr0 hr1 hr2 hr3 hr4 hr5 hr6 =>
        (hreg' r hra0 hr0 hr1 hr2 hr3 hr4 hr5 hr6).trans
          ((hsN_other r hr0 hr1).trans
            ((hreg1 r hra0 hr2 hr3 hr4 hr5 hr6).trans (hs20_other r hr2 hr3))),
      fun wa hwa =>
        (hmem' wa (by rcases hwa with h | h; exact Or.inl h; exact Or.inr (by omega))).trans
          ((hsN_mem wa).trans ((hmem1 wa (by rcases hwa with h | h; exact Or.inl (by omega); exact Or.inr h)).trans (hs20_mem wa)))⟩

/-- **Main verified specification of `procOctCount` (47 insns / 188 B).** -/
theorem procOctCount_spec {image : Image} {base : Word}
    (hcode : CodeAt image base procOctCount)
    (k a sh : Nat) (s : MachineState)
    (hk_pos : 1 ≤ k) (hk_le : k ≤ 16) (ha_le : a ≤ 24) (hsh : sh < 64)
    (hpc : s.pc = base)
    (hgp : s.getReg gp = 0x2000#64)
    (ha0 : s.getReg a0 = BitVec.ofNat 64 k)
    (ha1 : s.getReg a1 = BitVec.ofNat 64 a)
    (ha2 : s.getReg a2 = BitVec.ofNat 64 sh)
    (hra : (s.getReg ra).toNat % 2 = 0)
    (hidxs_lt : ∀ u < k, ((s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> sh).toNat < 2 ^ 30) :
    let idxs := (List.range k).map fun u => ((s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> sh).toNat
    ∃ (c : Nat) (s' : MachineState),
      c ≤ 15 + 10 * k + a * (7 + 20 * 16) ∧
      Steps image s c c s' ∧
      s'.pc = s.getReg ra ∧
      s'.getReg a0 = (if idxs.Pairwise (· < ·) then BitVec.ofNat 64 (octCountList a idxs) else 0x7FF#64) ∧
      (∀ r : Reg, r ≠ a0 → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 → s'.getReg r = s.getReg r) ∧
      (∀ wa : Word, (wa.toNat < 0x2520 ∨ 0x2520 + 8 * k ≤ wa.toNat) → s'.getMem wa = s.getMem wa) := by
  have hacc200_0 : accessValid (0x2200#64 : Word) 8 = true := by decide
  have hacc520_0 : accessValid (0x2520#64 : Word) 8 = true := by decide
  set raw0 := s.getMem 0x2200#64
  set v0 := raw0 >>> sh
  have hsh_mod : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt hsh]
  have st0 : Steps image s 1 1 ((s.setReg t0 raw0).setPC (base + 4#64)) :=
    (Asm.step_ld (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_ld ..) (by simpa using hpc))
      (by rw [hgp, se12_200, show (0x2000#64 : Word) + 0x200#64 = 0x2200#64 by decide]; exact hacc200_0)).of_state_eq (by
      rw [hgp, se12_200, show (0x2000#64 : Word) + 0x200#64 = 0x2200#64 by decide, hpc])
  have st1 : Steps image ((s.setReg t0 raw0).setPC (base + 4#64)) 1 1 ((s.setReg t0 v0).setPC (base + 8#64)) :=
    (step_srl (codeAt_fetch_at hcode (i := 1) (by rfl) (decode_srl ..) rfl)).of_state_eq (by
      simp only [getReg_setPC]
      rw [getReg_setReg_eq (by decide), getReg_setReg_ne _ _ _ _ (by decide), ha2, hsh_mod,
        pc_setPC', setReg_setPC, setReg_setReg_same, setPC_setPC, add_word_const])
  have st2 : Steps image ((s.setReg t0 v0).setPC (base + 8#64)) 1 1
      (((s.setReg t0 v0).setMem 0x2520#64 v0).setPC (base + 12#64)) :=
    (Asm.step_sd (codeAt_fetch_at hcode (i := 2) (by rfl) (decode_sd ..) rfl)
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hgp, se12_520,
            show (0x2000#64 : Word) + 0x520#64 = 0x2520#64 by decide]; exact hacc520_0)).of_state_eq (by
      simp only [getReg_setPC, se12_520, pc_setPC', setMem_setPC, setPC_setPC, add_word_const]
      rw [getReg_setReg_ne _ _ _ _ (by decide), hgp, getReg_setReg_eq (by decide),
        show (0x2000#64 : Word) + 0x520#64 = 0x2520#64 by decide])
  set s4 := (((s.setReg t0 v0).setMem 0x2520#64 v0).setReg t1 1#64).setPC (base + 16#64)
  have st3 : Steps image (((s.setReg t0 v0).setMem 0x2520#64 v0).setPC (base + 12#64)) 1 1 s4 :=
    (step_addi (codeAt_fetch_at hcode (i := 3) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
      rw [getReg_zero, signExtend12_one, BitVec.zero_add, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  have h4step : Steps image s 4 4 s4 :=
    Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 st3))) (by omega) (by omega)
  have hs4_other : ∀ r, r ≠ t0 → r ≠ t1 → s4.getReg r = s.getReg r := by
    intro r hr0 hr1; simp only [s4, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr1), getReg_setMem, getReg_setReg_ne _ _ _ _ (Ne.symm hr0)]
  have hs4_mem_ne : ∀ wa, wa ≠ 0x2520#64 → s4.getMem wa = s.getMem wa := fun wa hne => by
    simp only [s4, getMem_setPC, getMem_setReg, getMem_setMem_ne hne]
  have hs4_mem_2200 : ∀ u < k, s4.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u)) =
      s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u)) := fun u hu => by
    apply hs4_mem_ne; intro heq; have ht := congrArg BitVec.toNat heq
    rw [arr_slot_toNat (n := 16) (by rw [show (0x2200#64 : Word).toNat = 0x2200 by decide]; unfold MEMORY_BYTES; omega) (by omega),
      show (0x2200#64 : Word).toNat = 0x2200 by decide,
      show (0x2520#64 : Word).toNat = 0x2520 by decide] at ht; omega
  have hidxs_s4 :
      (List.range k).map (fun u => ((s4.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> sh).toNat) =
      (List.range k).map (fun u => ((s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> sh).toNat) := by
    apply List.map_congr_left; intro u hu; rw [List.mem_range] at hu; rw [hs4_mem_2200 u hu]
  have hphA := procOctCount_phaseA hcode hk_pos hk_le hsh (k - 1) 1 s4 (by omega) (le_refl _) rfl
    ((hs4_other gp (by decide) (by decide)).trans hgp)
    ((hs4_other a0 (by decide) (by decide)).trans ha0)
    ((hs4_other a2 (by decide) (by decide)).trans ha2)
    (by simp only [s4, getReg_setPC]; rw [getReg_setReg_eq (by decide)])
    (by simp only [s4, getReg_setPC, Nat.sub_self, Nat.mul_zero, BitVec.add_zero]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setMem, getReg_setReg_eq (by decide),
          hs4_mem_ne 0x2200#64 (by decide)])
    (by rw [hs4_other ra (by decide) (by decide)]; exact hra)
    (fun u hu => by
      have hu0 : u = 0 := by omega
      subst hu0; simp only [Nat.mul_zero, BitVec.add_zero, s4, getMem_setPC, getMem_setReg, getMem_setMem_eq]
      rw [getMem_setMem_ne (by decide)]; rfl)
    (fun u hu => by omega)
  rw [hidxs_s4] at hphA
  by_cases hpair : ((List.range k).map fun u => ((s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> sh).toNat).Pairwise (· < ·)
  · simp only [hpair, ↓reduceIte]
    obtain ⟨cA, sA, hcA, hstepsA, hpcA, hregA, hmemA, hcpA⟩ := hphA.1 hpair
    have hA_a0 : sA.getReg a0 = BitVec.ofNat 64 k :=
      (hregA a0 (by decide) (by decide) (by decide) (by decide)).trans ((hs4_other a0 (by decide) (by decide)).trans ha0)
    have hA_a1 : sA.getReg a1 = BitVec.ofNat 64 a :=
      (hregA a1 (by decide) (by decide) (by decide) (by decide)).trans ((hs4_other a1 (by decide) (by decide)).trans ha1)
    have hA_gp : sA.getReg gp = 0x2000#64 :=
      (hregA gp (by decide) (by decide) (by decide) (by decide)).trans ((hs4_other gp (by decide) (by decide)).trans hgp)
    have hA_ra : sA.getReg ra = s.getReg ra :=
      (hregA ra (by decide) (by decide) (by decide) (by decide)).trans (hs4_other ra (by decide) (by decide))
    have st14 : Steps image sA 1 1 ((sA.setReg t0 (BitVec.ofNat 64 k)).setPC (base + 60#64)) :=
      (step_addi (codeAt_fetch_at hcode (i := 14) (by rfl) (decode_addi ..) hpcA)).of_state_eq (by
        rw [hA_a0, signExtend12_zero, BitVec.add_zero, hpcA, add_word_const])
    have st15 : Steps image ((sA.setReg t0 (BitVec.ofNat 64 k)).setPC (base + 60#64)) 1 1
        (((sA.setReg t0 (BitVec.ofNat 64 k)).setReg a0 0#64).setPC (base + 64#64)) :=
      (step_addi (codeAt_fetch_at hcode (i := 15) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        rw [getReg_zero, signExtend12_zero, BitVec.zero_add, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
    set s17 := (((sA.setReg t0 (BitVec.ofNat 64 k)).setReg a0 0#64).setReg t1 (BitVec.ofNat 64 a)).setPC (base + 68#64)
    have st16 : Steps image (((sA.setReg t0 (BitVec.ofNat 64 k)).setReg a0 0#64).setPC (base + 64#64)) 1 1 s17 :=
      (step_addi (codeAt_fetch_at hcode (i := 16) (by rfl) (decode_addi ..) rfl)).of_state_eq (by
        simp only [getReg_setPC, signExtend12_zero, BitVec.add_zero, pc_setPC', setReg_setPC, setPC_setPC, add_word_const]
        rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hA_a1])
    have hs17_other : ∀ r, r ≠ a0 → r ≠ t0 → r ≠ t1 → s17.getReg r = sA.getReg r := by
      intro r hra0 hr0 hr1; simp only [s17, getReg_setPC]
      rw [getReg_setReg_ne _ _ _ _ (Ne.symm hr1), getReg_setReg_ne _ _ _ _ (Ne.symm hra0),
        getReg_setReg_ne _ _ _ _ (Ne.symm hr0)]
    have hs17_mem : ∀ wa, s17.getMem wa = sA.getMem wa := fun wa => by
      simp only [s17, getMem_setPC, getMem_setReg]
    have hxs_s17 : (List.range k).map (fun u => (s17.getMem (0x2520#64 + BitVec.ofNat 64 (8 * u))).toNat) =
        (List.range k).map (fun u => ((s.getMem (0x2200#64 + BitVec.ofNat 64 (8 * u))) >>> sh).toNat) := by
      apply List.map_congr_left; intro u hu; rw [List.mem_range] at hu
      rw [hs17_mem, hcpA u hu, hs4_mem_2200 u hu]
    obtain ⟨cB, s', hcB, hstepsB, hpc', ha0', hreg', hmem'⟩ :=
      procOctCount_phaseB_outer hcode a k 0 s17 hk_le ha_le (by have := Nat.mul_le_mul ha_le hk_le; omega) rfl
        ((hs17_other gp (by decide) (by decide) (by decide)).trans hA_gp)
        (by simp only [s17, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)])
        (by simp only [s17, getReg_setPC]; rw [getReg_setReg_eq (by decide)])
        (by simp only [s17, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)])
        (by rw [hs17_other ra (by decide) (by decide) (by decide), hA_ra]; exact hra)
        (fun d hd => by rw [hs17_mem, hcpA d hd, hs4_mem_2200 d hd]; exact hidxs_lt d hd)
    rw [hxs_s17, Nat.zero_add] at ha0'
    refine ⟨4 + cA + 3 + cB, s', by omega,
      Steps.of_eq (Steps.trans h4step (Steps.trans hstepsA
        (Steps.trans st14 (Steps.trans st15 (Steps.trans st16 hstepsB))))) (by omega) (by omega),
      hpc'.trans ((hs17_other ra (by decide) (by decide) (by decide)).trans hA_ra),
      ha0',
      fun r hra0 hr0 hr1 hr2 hr3 hr4 hr5 hr6 =>
        (hreg' r hra0 hr0 hr1 hr2 hr3 hr4 hr5 hr6).trans
          ((hs17_other r hra0 hr0 hr1).trans
            ((hregA r hr0 hr1 hr2 hr3).trans (hs4_other r hr0 hr1))),
      fun wa hwa =>
        (hmem' wa hwa).trans ((hs17_mem wa).trans ((hmemA wa hwa).trans
          (hs4_mem_ne wa (by intro heq; rw [heq, show (0x2520#64 : Word).toNat = 0x2520 by decide] at hwa; omega))))⟩
  · simp only [hpair, ↓reduceIte]
    obtain ⟨cA, s', hcA, hstepsA, hpc', ha0', hreg', hmem'⟩ := hphA.2 hpair
    refine ⟨4 + cA, s', by omega,
      Steps.of_eq (Steps.trans h4step hstepsA) (by omega) (by omega),
      hpc'.trans (hs4_other ra (by decide) (by decide)), ha0',
      fun r hra0 hr0 hr1 hr2 hr3 _ _ _ => (hreg' r hra0 hr0 hr1 hr2 hr3).trans (hs4_other r hr0 hr1),
      fun wa hwa => (hmem' wa hwa).trans
        (hs4_mem_ne wa (by intro heq; rw [heq, show (0x2520#64 : Word).toNat = 0x2520 by decide] at hwa; omega))⟩

end ShrincsGolfCandidate.W3.Ref

#print axioms ShrincsGolfCandidate.W3.Ref.procSortWords_spec
#print axioms ShrincsGolfCandidate.W3.Ref.procOctCount_spec

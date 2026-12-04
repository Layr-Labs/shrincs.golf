import ShrincsGolfCandidate.W3.Ref.Common
import ShrincsGolfCandidate.W3.Ref.SortOct

/-!
# Wave 3 Octopus Bridges (`SortOct ↔ W3.Spec`) and Verified `procOctMerge` CPS Spec

1. Pure algebraic bridges between `W3/Ref/SortOct` (`octStepList`, `octCountList`, `readArr`,
   `procSortWords_spec`, `procOctCount_spec`) and frozen `W3/Spec/Cpors` (`cpSorted`, `cpIdxs`,
   `ascStrict`, `octStep`, `octSize`, `octNodes`, `octLevel`, `octClimb`).
2. Verified CPS refinement + tight cycle ceiling for `procOctMerge` (78 insns / 312 B)
   matching `W3.Spec.octClimb` over `a` levels (`≤ 8 + 7*a + 173 * octNodesAux a idxs` cycles,
   exact `octNodesAux a idxs` compressions).
-/

namespace ShrincsGolfCandidate.W3.Ref
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W3.Asm ShrincsGolfCandidate.W3.Prog ShrincsGolfCandidate.W3.Spec
open MachineState OracleComp

/-! ### 1. Pure `SortOct ↔ W3.Spec` algebraic bridges -/

theorem ascStrict_iff_pairwise : ∀ xs : List Nat, ascStrict xs = true ↔ xs.Pairwise (· < ·)
  | [] => by simp [ascStrict]
  | [x] => by simp [ascStrict]
  | x :: y :: rest => by
      rw [ascStrict, Bool.and_eq_true, decide_eq_true_eq, ascStrict_iff_pairwise (y :: rest)]
      simp only [List.pairwise_cons]
      constructor
      · rintro ⟨hxy, hy, hrest⟩
        refine ⟨?_, hy, hrest⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact hxy
        · exact Nat.lt_trans hxy (hy z hzr)
      · rintro ⟨hx, hy, hrest⟩
        exact ⟨hx y (List.mem_cons_self ..), hy, hrest⟩
termination_by xs => xs.length

theorem octStepList_eq_octStep :
    ∀ xs : List Nat, xs.Pairwise (· < ·) →
      (octStepList xs).2 = (octStep xs).1 ∧ (octStepList xs).1 = (octStep xs).2
  | [], _ => by simp [octStepList, octStep]
  | [x], _ => by simp [octStepList, octStep]
  | x :: y :: rest, hpw => by
      have hxy : x < y := (List.pairwise_cons.mp hpw).1 y (List.mem_cons_self ..)
      have hpw_yr : (y :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hpw_r : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpw_yr).2
      have hiff : (x % 2 = 0 ∧ y = x + 1) ↔ x / 2 = y / 2 := by omega
      simp only [octStepList]
      rw [octStep]
      by_cases hdiv : x / 2 = y / 2
      · have hmod : x % 2 = 0 ∧ y = x + 1 := hiff.mpr hdiv
        simp only [if_pos hmod, if_pos hdiv]
        have ⟨h1, h2⟩ := octStepList_eq_octStep rest hpw_r
        exact ⟨congrArg (x / 2 :: ·) h1, h2⟩
      · have hmod : ¬ (x % 2 = 0 ∧ y = x + 1) := fun h => hdiv (hiff.mp h)
        simp only [if_neg hmod, if_neg hdiv]
        have ⟨h1, h2⟩ := octStepList_eq_octStep (y :: rest) hpw_yr
        exact ⟨congrArg (x / 2 :: ·) h1, congrArg (· + 1) h2⟩
termination_by xs => xs.length

theorem octStep_mem_ge : ∀ (xs : List Nat) (a : Nat),
    (∀ u ∈ xs, a ≤ u) → ∀ v ∈ (octStep xs).1, a / 2 ≤ v
  | [], _, _, _, hv => by rw [octStep] at hv; simp at hv
  | [x], a, hge, v, hv => by
      rw [octStep] at hv; simp only [List.mem_singleton] at hv; subst hv
      have := hge x (by simp); omega
  | x :: y :: rest, a, hge, v, hv => by
      rw [octStep] at hv
      split_ifs at hv with hdiv
      · simp only [List.mem_cons] at hv
        rcases hv with rfl | hv
        · have := hge x (by simp); omega
        · exact octStep_mem_ge rest a (fun u hu => hge u (by simp [hu])) v hv
      · simp only [List.mem_cons] at hv
        rcases hv with rfl | hv
        · have := hge x (by simp); omega
        · exact octStep_mem_ge (y :: rest) a (fun u hu => hge u (by simp [hu])) v hv
termination_by xs => xs.length

theorem octStep_mem_lt : ∀ (xs : List Nat) (B : Nat),
    (∀ u ∈ xs, u < 2 * B) → ∀ v ∈ (octStep xs).1, v < B
  | [], _, _, _, hv => by rw [octStep] at hv; simp at hv
  | [x], B, hlt, v, hv => by
      rw [octStep] at hv; simp only [List.mem_singleton] at hv; subst hv
      have := hlt x (by simp); omega
  | x :: y :: rest, B, hlt, v, hv => by
      rw [octStep] at hv
      split_ifs at hv with hdiv
      · simp only [List.mem_cons] at hv
        rcases hv with rfl | hv
        · have := hlt x (by simp); omega
        · exact octStep_mem_lt rest B (fun u hu => hlt u (by simp [hu])) v hv
      · simp only [List.mem_cons] at hv
        rcases hv with rfl | hv
        · have := hlt x (by simp); omega
        · exact octStep_mem_lt (y :: rest) B (fun u hu => hlt u (by simp [hu])) v hv
termination_by xs => xs.length

theorem octStep_pairwise : ∀ xs : List Nat, xs.Pairwise (· < ·) → (octStep xs).1.Pairwise (· < ·)
  | [], _ => by rw [octStep]; simp
  | [x], _ => by rw [octStep]; simp
  | x :: y :: rest, hpw => by
      have hx := (List.pairwise_cons.mp hpw).1
      have hpw_yr := (List.pairwise_cons.mp hpw).2
      have hy := (List.pairwise_cons.mp hpw_yr).1
      have hpw_r := (List.pairwise_cons.mp hpw_yr).2
      have hxy : x < y := hx y (List.mem_cons_self ..)
      rw [octStep]
      split_ifs with hdiv
      · rw [List.pairwise_cons]
        refine ⟨?_, octStep_pairwise rest hpw_r⟩
        intro v hv
        have hge : ∀ u ∈ rest, y + 1 ≤ u := fun u hu => hy u hu
        have hvge := octStep_mem_ge rest (y + 1) hge v hv
        omega
      · rw [List.pairwise_cons]
        refine ⟨?_, octStep_pairwise (y :: rest) hpw_yr⟩
        intro v hv
        have hge : ∀ u ∈ (y :: rest), y ≤ u := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hur
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (hy u hur)
        have hvge := octStep_mem_ge (y :: rest) y hge v hv
        omega
termination_by xs => xs.length

theorem octCountList_eq_octSizeAux :
    ∀ (lvl : Nat) (xs : List Nat), xs.Pairwise (· < ·) →
      octCountList lvl xs = octSizeAux lvl xs
  | 0, _, _ => rfl
  | lvl + 1, xs, hpw => by
      simp only [octCountList, octSizeAux]
      have ⟨h2, h1⟩ := octStepList_eq_octStep xs hpw
      rw [h1, h2, octCountList_eq_octSizeAux lvl (octStep xs).1 (octStep_pairwise xs hpw)]

theorem octCountList_eq_octSize {xs : List Nat} (hpw : xs.Pairwise (· < ·)) :
    octCountList CP_A xs = octSize xs :=
  octCountList_eq_octSizeAux CP_A xs hpw

theorem cpSorted_perm (d : BitVec 256) :
    (cpSorted d).Perm (List.ofFn (fun j : Fin 9 => (hmsgField d j).toNat)) :=
  List.perm_insertionSort _ _

theorem cpSorted_pairwise (d : BitVec 256) :
    (cpSorted d).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort _ _

theorem cpSorted_mem_lt (d : BitVec 256) : ∀ f ∈ cpSorted d, f < 2 ^ 18 := by
  intro f hf
  have hmem := (cpSorted_perm d).subset hf
  rw [List.mem_ofFn] at hmem
  rcases hmem with ⟨j, rfl⟩
  exact (hmsgField d j).isLt

theorem sorted_words_eq_cpSorted (d : BitVec 256) (ws : List Word)
    (hperm : ws.Perm (List.ofFn (fun j : Fin 9 => (hmsgField d j).zeroExtend 64)))
    (hpw : ws.Pairwise (fun u v => u.toNat ≤ v.toNat)) :
    ws.map BitVec.toNat = cpSorted d := by
  have hmap_src : (List.ofFn (fun j : Fin 9 => (hmsgField d j).zeroExtend 64)).map BitVec.toNat =
      List.ofFn (fun j : Fin 9 => (hmsgField d j).toNat) := by
    rw [List.map_ofFn]; apply congrArg List.ofFn; funext j
    simp only [Function.comp_def, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (hmsgField d j).isLt (by decide))
  have hpermNat : (ws.map BitVec.toNat).Perm (cpSorted d) :=
    ((hperm.map BitVec.toNat).trans (by rw [hmap_src])).trans (cpSorted_perm d).symm
  have hpwNat : (ws.map BitVec.toNat).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr hpw
  exact hpermNat.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2) hpwNat (cpSorted_pairwise d)

theorem octLevel_map_fst (pos : BitVec 43) (l : Nat) :
    ∀ (nodes : List (Nat × Bytes 16)) (auth : List (Bytes 16)) (H : Hash),
      (evalWithAnswerFn H (octLevel pos l nodes auth)).1.map Prod.fst =
        (octStep (nodes.map Prod.fst)).1
  | [], _, _ => by simp [octLevel, octStep]
  | [(x, v)], auth, H => by
      simp only [octLevel, octStep, List.map_cons, List.map_nil]
      split_ifs <;> simp
  | (x, v) :: (y, u) :: rest, auth, H => by
      simp only [octLevel, List.map_cons]
      rw [octStep]
      split_ifs with hdiv hmod
      · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.map_cons]
        exact congrArg (x / 2 :: ·) (octLevel_map_fst pos l rest auth H)
      · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.map_cons]
        exact congrArg (x / 2 :: ·) (octLevel_map_fst pos l ((y, u) :: rest) auth.tail H)
      · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.map_cons]
        exact congrArg (x / 2 :: ·) (octLevel_map_fst pos l ((y, u) :: rest) auth.tail H)
termination_by nodes _ _ => nodes.length

/-! ### 2. Sign-extension, address, and bit-arithmetic helpers for `procOctMerge` -/

private theorem se21_neg252 : signExtend21 0x1FFF04#21 = (-252#64) := by decide
private theorem se21_neg280 : signExtend21 0x1FFEE8#21 = (-280#64) := by decide
private theorem se12_420 : signExtend12 0x420#12 = 0x420#64 := by decide
private theorem se12_428 : signExtend12 0x428#12 = 0x428#64 := by decide
private theorem se12_430 : signExtend12 0x430#12 = 0x430#64 := by decide
private theorem se12_438 : signExtend12 0x438#12 = 0x438#64 := by decide
private theorem se12_520 : signExtend12 0x520#12 = 0x520#64 := by decide
private theorem se12_528 : signExtend12 0x528#12 = 0x528#64 := by decide

private theorem octAux_addr_toNat (i : Nat) (hi : i < 16) :
    (BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (3#6 : BitVec 6).toNat) + 0x520#64).toNat =
      ADDR_OCT_AUX + 8 * i := by
  have h1 : (BitVec.ofNat 64 i <<< (3#6 : BitVec 6).toNat).toNat = 8 * i := by
    rw [show (3#6 : BitVec 6).toNat = 3 by rfl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : i * 2 ^ 3 < 2 ^ 64)]; omega
  have hSB : SCRATCH_BASE = 0x2000 := rfl
  have hOA : ADDR_OCT_AUX = 0x2520 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, h1,
    show (0x520#64 : Word).toNat = 0x520 by decide,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem octAux_addr_eq (i : Nat) (hi : i < 16) :
    BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (3#6 : BitVec 6).toNat) + signExtend12 0x520#12 =
      BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [se12_520, octAux_addr_toNat i hi, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have : ADDR_OCT_AUX = 0x2520 := rfl; omega)]

private theorem octAux_addr8_eq (i : Nat) (hi : i + 1 < 16) :
    BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (3#6 : BitVec 6).toNat) + signExtend12 0x528#12 =
      BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * (i + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 i <<< (3#6 : BitVec 6).toNat).toNat = 8 * i := by
    rw [show (3#6 : BitVec 6).toNat = 3 by rfl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : i * 2 ^ 3 < 2 ^ 64)]; omega
  have hSB : SCRATCH_BASE = 0x2000 := rfl
  have hOA : ADDR_OCT_AUX = 0x2520 := rfl
  rw [se12_528, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, h1,
    show (0x528#64 : Word).toNat = 0x528 by decide, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem octNode_addr_eq (i : Nat) (hi : i < 16) :
    BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat) + signExtend12 0x420#12 =
      BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat).toNat = 16 * i := by
    rw [show (4#6 : BitVec 6).toNat = 4 by rfl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : i * 2 ^ 4 < 2 ^ 64)]; omega
  have hSB : SCRATCH_BASE = 0x2000 := rfl
  have hON : ADDR_OCT_NODES = 0x2420 := rfl
  rw [se12_420, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, h1,
    show (0x420#64 : Word).toNat = 0x420 by decide, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem octNode_addr8_eq (i : Nat) (hi : i < 16) :
    BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat) + signExtend12 0x428#12 =
      BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i) + 8#64 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat).toNat = 16 * i := by
    rw [show (4#6 : BitVec 6).toNat = 4 by rfl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : i * 2 ^ 4 < 2 ^ 64)]; omega
  have hSB : SCRATCH_BASE = 0x2000 := rfl
  have hON : ADDR_OCT_NODES = 0x2420 := rfl
  rw [se12_428, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, h1,
    show (0x428#64 : Word).toNat = 0x428 by decide, show (8#64 : Word).toNat = 8 by decide,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem octNode_addr16_eq (i : Nat) (hi : i + 1 < 16) :
    BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat) + signExtend12 0x430#12 =
      BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * (i + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat).toNat = 16 * i := by
    rw [show (4#6 : BitVec 6).toNat = 4 by rfl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : i * 2 ^ 4 < 2 ^ 64)]; omega
  have hSB : SCRATCH_BASE = 0x2000 := rfl
  have hON : ADDR_OCT_NODES = 0x2420 := rfl
  rw [se12_430, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, h1,
    show (0x430#64 : Word).toNat = 0x430 by decide, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem octNode_addr24_eq (i : Nat) (hi : i + 1 < 16) :
    BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat) + signExtend12 0x438#12 =
      BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * (i + 1)) + 8#64 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat).toNat = 16 * i := by
    rw [show (4#6 : BitVec 6).toNat = 4 by rfl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : i * 2 ^ 4 < 2 ^ 64)]; omega
  have hSB : SCRATCH_BASE = 0x2000 := rfl
  have hON : ADDR_OCT_NODES = 0x2420 := rfl
  rw [se12_438, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, h1,
    show (0x438#64 : Word).toNat = 0x438 by decide, show (8#64 : Word).toNat = 8 by decide,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bitvec_xor1_eq_iff {x y : Nat} (hx : x < 2 ^ 30) (hy : y < 2 ^ 30) (hmod : x % 2 = 0) :
    (BitVec.ofNat 64 y ^^^ signExtend12 1#12 = BitVec.ofNat 64 x) ↔ y = x + 1 := by
  rw [signExtend12_one]
  constructor
  · intro heq
    have hbit : ∀ i : Nat, y.testBit i = (x + 1).testBit i := by
      intro i
      by_cases hi : i < 64
      · have h := congrArg (fun w : Word => w.getLsbD i) heq
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and] at h
        cases i with
        | zero =>
            simp only [Nat.testBit_zero] at h ⊢
            have h1 : (1 : Nat) % 2 = 1 := rfl
            have hx0 : x % 2 = 0 := hmod
            have hxp : (x + 1) % 2 = 1 := by omega
            simp only [hx0, hxp] at h ⊢
            cases hmod_y : y % 2 == 1 <;> simp_all
        | succ j =>
            have h1 : (1 : Nat).testBit (j + 1) = false := by
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ j + 1); omega)]; rfl
            rw [h1, Bool.xor_false] at h
            rw [h]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : (x + 1) / 2 ^ (j + 1) = x / 2 ^ (j + 1) := by
              rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
                show (x + 1) / 2 = x / 2 by omega]
            rw [hdiv]
      · have hp : 2 ^ 30 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    exact Nat.eq_of_testBit_eq hbit
  · rintro rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    cases i with
    | zero =>
        simp only [Nat.testBit_zero]
        have h1 : (1 : Nat) % 2 = 1 := rfl
        have hxp : (x + 1) % 2 = 1 := by omega
        simp [hmod, hxp]
    | succ j =>
        have h1 : (1 : Nat).testBit (j + 1) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ j + 1); omega)]; rfl
        rw [h1, Bool.xor_false]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (x + 1) / 2 ^ (j + 1) = x / 2 ^ (j + 1) := by
          rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            show (x + 1) / 2 = x / 2 by omega]
        rw [hdiv]

private theorem and_one_mod2' (n : Nat) :
    (BitVec.ofNat 64 n &&& signExtend12 1#12) = BitVec.ofNat 64 (n % 2) := by
  rw [signExtend12_one]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases i with
  | zero =>
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
      simp [Nat.testBit_zero]
  | succ j =>
      have hp : 2 ≤ 2 ^ (j + 1) := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ j + 1); simpa using this
      have h1 : (1#64 : Word).getLsbD (j + 1) = false := by
        rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
          Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; rfl
      have hm : (BitVec.ofNat 64 (n % 2)).getLsbD (j + 1) = false := by
        rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
          Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; rfl
      simp [h1, hm]

private theorem ushiftRight_one_div2' {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> (1#6 : BitVec 6).toNat = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [show (1#6 : BitVec 6).toNat = 1 by rfl, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem addrHdrW1_cpNode_eq {height nodeIdx : Nat}
    (hh : height < 2 ^ 16) (hn : nodeIdx < 2 ^ 16) :
    BitVec.ofNat 64 height ||| (BitVec.ofNat 64 nodeIdx <<< (16#6 : BitVec 6).toNat) =
      addrHdrW1 (addr16 height) (addr16 nodeIdx) 0#16 0#16 := by
  have h16 : (16#6 : BitVec 6).toNat = 16 := rfl
  rw [h16, addrHdrW1_eq_or]
  have hA : (addr16 height).zeroExtend 64 = BitVec.ofNat 64 height := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr16, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt (by omega : height < 2 ^ 64)]
  have hB : (addr16 nodeIdx).zeroExtend 64 = BitVec.ofNat 64 nodeIdx := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr16, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : nodeIdx < 2 ^ 64)]
  rw [hA, hB]
  have hz : (0#16 : BitVec 16).zeroExtend 64 = 0#64 := rfl
  rw [hz]
  have h0a : ((0#64 : Word) <<< 32) = 0#64 := rfl
  have h0b : ((0#64 : Word) <<< 48) = 0#64 := rfl
  rw [h0a, h0b, BitVec.or_zero, BitVec.or_zero]

/-! ### 3. Active Octopus state predicate & micro-step lemmas for `procOctMerge` -/

/-- `OctBufAt s start nodes`: starting at slot `start`, `OCT_AUX[start + j]` holds `nodes[j].1`
and `OCT_NODES[start + j]` holds `nodes[j].2` for all `j < nodes.length`. -/
def OctBufAt (s : MachineState) (start : Nat) (nodes : List (Nat × Bytes 16)) : Prop :=
  ∀ (j : Nat) (hj : j < nodes.length),
    s.getMem (BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * (start + j))) = BitVec.ofNat 64 (nodes[j]'hj).1 ∧
    Words16At s (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * (start + j))) (nodes[j]'hj).2

/-- `AuthListAt s ptr auth`: aligned 16B nodes `auth[j]` reside at `ptr + 16*j`. -/
def AuthListAt (s : MachineState) (ptr : Word) (auth : List (Bytes 16)) : Prop :=
  ∀ (j : Nat) (hj : j < auth.length),
    Words16At s (ptr + BitVec.ofNat 64 (16 * j)) (auth[j]'hj)

@[simp] theorem octBufAt_setPC {s : MachineState} {pc' : Word} {start : Nat} {nodes : List (Nat × Bytes 16)} :
    OctBufAt (s.setPC pc') start nodes ↔ OctBufAt s start nodes := by
  simp [OctBufAt, Words16At]

@[simp] theorem octBufAt_setReg {s : MachineState} {r : Reg} {v : Word} {start : Nat} {nodes : List (Nat × Bytes 16)} :
    OctBufAt (s.setReg r v) start nodes ↔ OctBufAt s start nodes := by
  simp [OctBufAt, Words16At]

@[simp] theorem authListAt_setPC {s : MachineState} {pc' ptr : Word} {auth : List (Bytes 16)} :
    AuthListAt (s.setPC pc') ptr auth ↔ AuthListAt s ptr auth := by
  simp [AuthListAt, Words16At]

@[simp] theorem authListAt_setReg {s : MachineState} {r : Reg} {v ptr : Word} {auth : List (Bytes 16)} :
    AuthListAt (s.setReg r v) ptr auth ↔ AuthListAt s ptr auth := by
  simp [AuthListAt, Words16At]

/-- Insns `53..56` (`base + 212..228`, 4 steps): `parentIdx := t2 >>> 1`, `HASH_IN[8] := height | (parentIdx << 16)`. -/
private theorem steps_octMerge_hdr {image : Image} {base : Word}
    (hcode : CodeAt image base procOctMerge)
    (s : MachineState) (x height : Nat)
    (hx : x < 2 ^ 17) (hh : height < 2 ^ 16)
    (hpc : s.pc = base + 212#64)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (ht2 : s.getReg t2 = BitVec.ofNat 64 x)
    (ha6 : s.getReg a6 = BitVec.ofNat 64 height) :
    let hdrW1 := addrHdrW1 (addr16 height) (addr16 (x / 2)) 0#16 0#16
    ∃ s', Steps image s 4 4 s' ∧
      s'.pc = base + 228#64 ∧
      s'.getReg t2 = BitVec.ofNat 64 (x / 2) ∧
      (∀ r, r ≠ t2 → r ≠ t5 → s'.getReg r = s.getReg r) ∧
      s'.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = hdrW1 ∧
      (∀ wa, wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) → s'.getMem wa = s.getMem wa) := by
  let hdrW1 := addrHdrW1 (addr16 height) (addr16 (x / 2)) 0#16 0#16
  have haddr8 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 8#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 8) := by decide
  let p1 := s.setReg t2 (BitVec.ofNat 64 (x / 2))
  have st53 : Steps image s 1 1 (p1.setPC (base + 216#64)) :=
    (step_srli (codeAt_fetch_at hcode (i := 53) (by rfl) (decode_srli ..) (by simpa using hpc))).of_state_eq
      (by rw [ht2, ushiftRight_one_div2' (by omega), hpc, add_word_const])
  let p2 := p1.setReg t5 (BitVec.ofNat 64 (x / 2) <<< (16#6 : BitVec 6).toNat)
  have st54 : Steps image (p1.setPC (base + 216#64)) 1 1 (p2.setPC (base + 220#64)) :=
    (step_slli (codeAt_fetch_at hcode (i := 54) (by rfl) (decode_slli ..) rfl)).of_state_eq
      (by dsimp only [p2, p1]; rw [getReg_setPC, getReg_setReg_eq (by decide), pc_setPC',
            setReg_setPC, setPC_setPC, add_word_const])
  let p3 := p2.setReg t5 hdrW1
  have st55 : Steps image (p2.setPC (base + 220#64)) 1 1 (p3.setPC (base + 224#64)) :=
    (step_or (codeAt_fetch_at hcode (i := 55) (by rfl) (decode_or ..) rfl)).of_state_eq
      (by dsimp only [p3, p2, p1, hdrW1]
          simp only [getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            ha6, getReg_setReg_eq (by decide), addrHdrW1_cpNode_eq hh (by omega),
            pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  have hp3_gp : p3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    dsimp only [p3, p2, p1]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
      getReg_setReg_ne _ _ _ _ (by decide), hgp]
  let s' := (p3.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) hdrW1).setPC (base + 228#64)
  have st56 : Steps image (p3.setPC (base + 224#64)) 1 1 s' :=
    (Asm.step_sd (codeAt_fetch_at hcode (i := 56) (by rfl) (decode_sd ..) rfl)
      (by rw [getReg_setPC, hp3_gp, haddr8]; decide)).of_state_eq
      (by dsimp only [s']; simp only [getReg_setPC]
          rw [hp3_gp, haddr8, pc_setPC', setMem_setPC, setPC_setPC, add_word_const]
          dsimp only [p3]; rw [getReg_setReg_eq (by decide)])
  refine ⟨s', Steps.of_eq (Steps.trans st53 (Steps.trans st54 (Steps.trans st55 st56))) (by omega) (by omega),
    rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only [s', p3, p2, p1]; rw [getReg_setPC, getReg_setMem,
      getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
  · intro r ht2' ht5'
    dsimp only [s', p3, p2, p1]; rw [getReg_setPC, getReg_setMem,
      getReg_setReg_ne _ _ _ _ ht5'.symm, getReg_setReg_ne _ _ _ _ ht5'.symm,
      getReg_setReg_ne _ _ _ _ ht2'.symm]
  · dsimp only [s']; rw [getMem_setPC, getMem_setMem_eq]
  · intro wa hne
    dsimp only [s', p3, p2, p1]; rw [getMem_setPC, getMem_setMem_ne hne, getMem_setReg, getMem_setReg, getMem_setReg]

/-- Insns `62..72` (`base + 248 -> base + 36`, 11 steps): write `(parentIdx, HASH_OUT[0..16))`
into `(OCT_AUX[w], OCT_NODES[w])`, increment `w += 1`, and jump back to `loop_i` (`base + 36`). -/
private theorem steps_octMerge_store {image : Image} {base : Word}
    (hcode : CodeAt image base procOctMerge)
    (s : MachineState) (w parentIdx : Nat) (node : Bytes 16)
    (hw : w < 16)
    (hpc : s.pc = base + 248#64)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (ht1 : s.getReg t1 = BitVec.ofNat 64 w)
    (ht2 : s.getReg t2 = BitVec.ofNat 64 parentIdx)
    (hout : Words16At s (BitVec.ofNat 64 ADDR_HASH_OUT) node) :
    ∃ s', Steps image s 11 11 s' ∧
      s'.pc = base + 36#64 ∧
      s'.getReg t1 = BitVec.ofNat 64 (w + 1) ∧
      (∀ r, r ≠ t1 → r ≠ t3 → r ≠ t4 → r ≠ t6 → s'.getReg r = s.getReg r) ∧
      s'.getMem (BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * w)) = BitVec.ofNat 64 parentIdx ∧
      Words16At s' (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w)) node ∧
      (∀ wa, wa ≠ BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * w) →
             wa ≠ BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w) →
             wa ≠ BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w) + 8#64 →
             s'.getMem wa = s.getMem wa) := by
  have hOA : ADDR_OCT_AUX = 0x2520 := rfl
  have hON : ADDR_OCT_NODES = 0x2420 := rfl
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hAuxAddr := octAux_addr_eq w hw
  have hN0Addr := octNode_addr_eq w hw
  have hN1Addr := octNode_addr8_eq w hw
  have haccAux : accessValid (BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * w)) 8 = true := by
    simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : ADDR_OCT_AUX + 8 * w < 2 ^ 64)]; omega
  have haccN0 : accessValid (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w)) 8 = true := by
    simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : ADDR_OCT_NODES + 16 * w < 2 ^ 64)]; omega
  have haccN1 : accessValid (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w) + 8#64) 8 = true := by
    have hto : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w) + 8#64).toNat = ADDR_OCT_NODES + 16 * w + 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : Word).toNat = 8 by decide,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, hto]; omega
  have haddrO0 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x180#12 = BitVec.ofNat 64 ADDR_HASH_OUT := by decide
  have haddrO1 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0x188#12 = BitVec.ofNat 64 ADDR_HASH_OUT + 8#64 := by decide
  -- 62: slli t3 t1 3
  let p63 := s.setReg t3 (BitVec.ofNat 64 w <<< (3#6 : BitVec 6).toNat)
  have st62 : Steps image s 1 1 (p63.setPC (base + 252#64)) :=
    (step_slli (codeAt_fetch_at hcode (i := 62) (by rfl) (decode_slli ..) (by simpa using hpc))).of_state_eq
      (by rw [ht1, hpc, add_word_const])
  -- 63: add t3 gp t3
  let p64 := p63.setReg t3 (BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 w <<< (3#6 : BitVec 6).toNat))
  have st63 : Steps image (p63.setPC (base + 252#64)) 1 1 (p64.setPC (base + 256#64)) :=
    (step_add (codeAt_fetch_at hcode (i := 63) (by rfl) (decode_add ..) rfl)).of_state_eq
      (by dsimp only [p64, p63]; simp only [getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (by decide), hgp,
            getReg_setReg_eq (by decide), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  -- 64: sd t3 t2 0x520
  let p65 := p64.setMem (BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * w)) (BitVec.ofNat 64 parentIdx)
  have st64 : Steps image (p64.setPC (base + 256#64)) 1 1 (p65.setPC (base + 260#64)) :=
    (Asm.step_sd (codeAt_fetch_at hcode (i := 64) (by rfl) (decode_sd ..) rfl)
      (by dsimp only [p64]; rw [getReg_setPC, getReg_setReg_eq (by decide), hAuxAddr]; exact haccAux)).of_state_eq
      (by dsimp only [p65, p64, p63]; simp only [getReg_setPC]
          rw [getReg_setReg_eq (by decide), hAuxAddr,
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht2,
            pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
  -- 65: slli t4 t1 4
  let p66 := p65.setReg t4 (BitVec.ofNat 64 w <<< (4#6 : BitVec 6).toNat)
  have st65 : Steps image (p65.setPC (base + 260#64)) 1 1 (p66.setPC (base + 264#64)) :=
    (step_slli (codeAt_fetch_at hcode (i := 65) (by rfl) (decode_slli ..) rfl)).of_state_eq
      (by dsimp only [p66, p65, p64, p63]; rw [getReg_setPC, getReg_setMem,
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht1,
            pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  -- 66: add t4 gp t4
  let p67 := p66.setReg t4 (BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 w <<< (4#6 : BitVec 6).toNat))
  have st66 : Steps image (p66.setPC (base + 264#64)) 1 1 (p67.setPC (base + 268#64)) :=
    (step_add (codeAt_fetch_at hcode (i := 66) (by rfl) (decode_add ..) rfl)).of_state_eq
      (by dsimp only [p67, p66, p65, p64, p63]; simp only [getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hgp,
            getReg_setReg_eq (by decide), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  have hp67_gp : p67.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    dsimp only [p67, p66, p65, p64, p63]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setMem,
      getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hgp]
  have hne_O0_Aux : BitVec.ofNat 64 ADDR_HASH_OUT ≠ BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * w) := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [show (BitVec.ofNat 64 ADDR_HASH_OUT).toNat = 0x2180 by decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at ht; omega
  have hne_O1_Aux : BitVec.ofNat 64 ADDR_HASH_OUT + 8#64 ≠ BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * w) := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [show (BitVec.ofNat 64 ADDR_HASH_OUT + 8#64).toNat = 0x2188 by decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at ht; omega
  have hne_O1_N0 : BitVec.ofNat 64 ADDR_HASH_OUT + 8#64 ≠ BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w) := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [show (BitVec.ofNat 64 ADDR_HASH_OUT + 8#64).toNat = 0x2188 by decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at ht; omega
  have hne_Aux_N0 : BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * w) ≠ BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w) := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
  have hne_Aux_N1 : BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * w) ≠ BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w) + 8#64 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : Word).toNat = 8 by decide,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
  have hne_N0_N1 : BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w) ≠ BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w) + 8#64 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : Word).toNat = 8 by decide,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
  -- 67: ld t6 gp 0x180
  let p68 := p67.setReg t6 (node.extractLsb' 0 64)
  have st67 : Steps image (p67.setPC (base + 268#64)) 1 1 (p68.setPC (base + 272#64)) :=
    (Asm.step_ld (codeAt_fetch_at hcode (i := 67) (by rfl) (decode_ld ..) rfl)
      (by rw [getReg_setPC, hp67_gp, haddrO0]; decide)).of_state_eq
      (by dsimp only [p68]; rw [getReg_setPC, hp67_gp, haddrO0, getMem_setPC]
          dsimp only [p67, p66, p65, p64, p63]
          rw [getMem_setReg, getMem_setReg, getMem_setMem_ne hne_O0_Aux, getMem_setReg, getMem_setReg,
            hout.1, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  -- 68: sd t4 t6 0x420
  let p69 := p68.setMem (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w)) (node.extractLsb' 0 64)
  have st68 : Steps image (p68.setPC (base + 272#64)) 1 1 (p69.setPC (base + 276#64)) :=
    (Asm.step_sd (codeAt_fetch_at hcode (i := 68) (by rfl) (decode_sd ..) rfl)
      (by dsimp only [p68, p67]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_eq (by decide), hN0Addr]; exact haccN0)).of_state_eq
      (by dsimp only [p69, p68, p67]; simp only [getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_eq (by decide), hN0Addr, getReg_setReg_eq (by decide),
            pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
  -- 69: ld t6 gp 0x188
  let p70 := p69.setReg t6 (node.extractLsb' 64 64)
  have st69 : Steps image (p69.setPC (base + 276#64)) 1 1 (p70.setPC (base + 280#64)) :=
    (Asm.step_ld (codeAt_fetch_at hcode (i := 69) (by rfl) (decode_ld ..) rfl)
      (by dsimp only [p69, p68]; rw [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide),
            hp67_gp, haddrO1]; decide)).of_state_eq
      (by dsimp only [p70]; rw [getReg_setPC, getMem_setPC]
          dsimp only [p69, p68]; rw [getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide), hp67_gp, haddrO1,
            getMem_setMem_ne hne_O1_N0, getMem_setReg]
          dsimp only [p67, p66, p65, p64, p63]
          rw [getMem_setReg, getMem_setReg, getMem_setMem_ne hne_O1_Aux, getMem_setReg, getMem_setReg,
            hout.2, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  -- 70: sd t4 t6 0x428
  let p71 := p70.setMem (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w) + 8#64) (node.extractLsb' 64 64)
  have st70 : Steps image (p70.setPC (base + 280#64)) 1 1 (p71.setPC (base + 284#64)) :=
    (Asm.step_sd (codeAt_fetch_at hcode (i := 70) (by rfl) (decode_sd ..) rfl)
      (by dsimp only [p70, p69, p68, p67]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hN1Addr]; exact haccN1)).of_state_eq
      (by dsimp only [p71, p70, p69, p68, p67]; simp only [getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hN1Addr,
            getReg_setReg_eq (by decide), pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
  -- 71: addi t1 t1 1
  have ht1_71 : p71.getReg t1 + signExtend12 1#12 = BitVec.ofNat 64 (w + 1) := by
    dsimp only [p71, p70, p69, p68, p67, p66, p65, p64, p63]
    rw [getReg_setMem, getReg_setReg_ne _ _ _ _ (by decide), getReg_setMem,
      getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
      getReg_setReg_ne _ _ _ _ (by decide), getReg_setMem,
      getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
      ht1, signExtend12_one, ← BitVec.ofNat_add]
  let p72 := p71.setReg t1 (BitVec.ofNat 64 (w + 1))
  have st71 : Steps image (p71.setPC (base + 284#64)) 1 1 (p72.setPC (base + 288#64)) :=
    (step_addi (codeAt_fetch_at hcode (i := 71) (by rfl) (decode_addi t1 t1 1#12) rfl)).of_state_eq
      (by dsimp only [p72]; rw [getReg_setPC, ht1_71, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  -- 72: j 0x1FFF04#21 (-252 -> +36)
  let s' := p72.setPC (base + 36#64)
  have st72 : Steps image (p72.setPC (base + 288#64)) 1 1 s' :=
    (step_jal (codeAt_fetch_at hcode (i := 72) (by rfl) (decode_jal zero 0x1FFF04#21 (by decide)) rfl)).of_state_eq
      (by dsimp only [s']; rw [setReg_zero, pc_setPC', se21_neg252, add_word_sub base 288 252 (by omega), setPC_setPC])
  refine ⟨s', Steps.of_eq (Steps.trans st62 (Steps.trans st63 (Steps.trans st64 (Steps.trans st65
    (Steps.trans st66 (Steps.trans st67 (Steps.trans st68 (Steps.trans st69 (Steps.trans st70
    (Steps.trans st71 st72)))))))))) (by omega) (by omega), rfl, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s', p72]; rw [getReg_setPC, getReg_setReg_eq (by decide)]
  · intro r ht1' ht3' ht4' ht6'
    dsimp only [s', p72, p71, p70, p69, p68, p67, p66, p65, p64, p63]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ ht1'.symm, getReg_setMem,
      getReg_setReg_ne _ _ _ _ ht6'.symm, getReg_setMem, getReg_setReg_ne _ _ _ _ ht6'.symm,
      getReg_setReg_ne _ _ _ _ ht4'.symm, getReg_setReg_ne _ _ _ _ ht4'.symm, getReg_setMem,
      getReg_setReg_ne _ _ _ _ ht3'.symm, getReg_setReg_ne _ _ _ _ ht3'.symm]
  · dsimp only [s', p72, p71, p70, p69, p68, p67, p66, p65]
    rw [getMem_setPC, getMem_setReg, getMem_setMem_ne hne_Aux_N1, getMem_setReg,
      getMem_setMem_ne hne_Aux_N0, getMem_setReg, getMem_setReg, getMem_setReg, getMem_setMem_eq]
  · constructor
    · dsimp only [s', p72, p71, p70, p69]
      rw [getMem_setPC, getMem_setReg, getMem_setMem_ne hne_N0_N1, getMem_setReg, getMem_setMem_eq]
    · dsimp only [s', p72, p71]
      rw [getMem_setPC, getMem_setReg, getMem_setMem_eq]
  · intro wa hA hN0 hN1
    dsimp only [s', p72, p71, p70, p69, p68, p67, p66, p65, p64, p63]
    rw [getMem_setPC, getMem_setReg, getMem_setMem_ne hN1, getMem_setReg, getMem_setMem_ne hN0,
      getMem_setReg, getMem_setReg, getMem_setReg, getMem_setMem_ne hA, getMem_setReg, getMem_setReg]


/-! ### 4. Dispatch & branch micro-lemmas for `procOctMerge` (`insns 9..56`) -/

private theorem bitvec_ult_ofNat_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a < b) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, decide_eq_true_eq]
  exact h

private theorem bitvec_ult_ofNat_ge {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : b ≤ a) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, decide_eq_false_iff_not]
  omega

/-- Insns `9..16` (`base + 36`, 8 steps): loop-body preamble loading `x = OCT_AUX[i]`,
computing `t3 = gp + 8*i`, `t4 = gp + 16*i`, and branching on `x % 2` (`+68` if even, `+172` if odd). -/
private theorem steps_octMerge_preamble {image : Image} {base : Word}
    (hcode : CodeAt image base procOctMerge)
    (s : MachineState) (i n x : Nat)
    (hin : i < n) (hn : n ≤ 16) (_hx : x < 2 ^ 17)
    (hpc : s.pc = base + 36#64)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (ha4 : s.getReg a4 = BitVec.ofNat 64 n)
    (ha7 : s.getReg a7 = BitVec.ofNat 64 i)
    (haux : s.getMem (BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * i)) = BitVec.ofNat 64 x) :
    ∃ s', Steps image s 8 8 s' ∧
      s'.pc = (if x % 2 = 0 then base + 68#64 else base + 172#64) ∧
      s'.getReg t2 = BitVec.ofNat 64 x ∧
      s'.getReg t3 = BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (3#6 : BitVec 6).toNat) ∧
      s'.getReg t4 = BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat) ∧
      (∀ r, r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → s'.getReg r = s.getReg r) ∧
      (∀ wa, s'.getMem wa = s.getMem wa) := by
  have hi16 : i < 16 := by omega
  have hOA : ADDR_OCT_AUX = 0x2520 := rfl
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hAuxAddr := octAux_addr_eq i hi16
  have haccAux : accessValid (BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * i)) 8 = true := by
    simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : ADDR_OCT_AUX + 8 * i < 2 ^ 64)]; omega
  -- 9: bgeu a7 a4 256 (not taken since i < n)
  have st9 : Steps image s 1 1 (s.setPC (base + 40#64)) :=
    (step_bgeu_not_taken (codeAt_fetch_at hcode (i := 9) (by rfl) (decode_bgeu a7 a4 256#13 (by decide)) (by simpa using hpc))
      (by rw [ha7, ha4]; exact bitvec_ult_ofNat_lt (by omega) (by omega) hin)).of_state_eq
      (by rw [hpc, add_word_const])
  -- 10: slli t3 a7 3
  let p11 := s.setReg t3 (BitVec.ofNat 64 i <<< (3#6 : BitVec 6).toNat)
  have st10 : Steps image (s.setPC (base + 40#64)) 1 1 (p11.setPC (base + 44#64)) :=
    (step_slli (codeAt_fetch_at hcode (i := 10) (by rfl) (decode_slli ..) rfl)).of_state_eq
      (by dsimp only [p11]; rw [getReg_setPC, ha7, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  -- 11: add t3 gp t3
  let p12 := p11.setReg t3 (BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (3#6 : BitVec 6).toNat))
  have st11 : Steps image (p11.setPC (base + 44#64)) 1 1 (p12.setPC (base + 48#64)) :=
    (step_add (codeAt_fetch_at hcode (i := 11) (by rfl) (decode_add ..) rfl)).of_state_eq
      (by dsimp only [p12, p11]; simp only [getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (by decide), hgp, getReg_setReg_eq (by decide),
            pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  -- 12: ld t2 t3 0x520
  let p13 := p12.setReg t2 (BitVec.ofNat 64 x)
  have st12 : Steps image (p12.setPC (base + 48#64)) 1 1 (p13.setPC (base + 52#64)) :=
    (Asm.step_ld (codeAt_fetch_at hcode (i := 12) (by rfl) (decode_ld ..) rfl)
      (by dsimp only [p12]; rw [getReg_setPC, getReg_setReg_eq (by decide), hAuxAddr]; exact haccAux)).of_state_eq
      (by dsimp only [p13, p12, p11]; simp only [getReg_setPC, getMem_setPC, getMem_setReg]
          rw [getReg_setReg_eq (by decide), hAuxAddr, haux, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  -- 13: slli t4 a7 4
  let p14 := p13.setReg t4 (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat)
  have st13 : Steps image (p13.setPC (base + 52#64)) 1 1 (p14.setPC (base + 56#64)) :=
    (step_slli (codeAt_fetch_at hcode (i := 13) (by rfl) (decode_slli ..) rfl)).of_state_eq
      (by dsimp only [p14, p13, p12, p11]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ha7,
            pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  -- 14: add t4 gp t4
  let p15 := p14.setReg t4 (BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat))
  have st14 : Steps image (p14.setPC (base + 56#64)) 1 1 (p15.setPC (base + 60#64)) :=
    (step_add (codeAt_fetch_at hcode (i := 14) (by rfl) (decode_add ..) rfl)).of_state_eq
      (by dsimp only [p15, p14, p13, p12, p11]; simp only [getReg_setPC]
          rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hgp,
            getReg_setReg_eq (by decide), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  -- 15: andi t5 t2 1
  let p16 := p15.setReg t5 (BitVec.ofNat 64 (x % 2))
  have st15 : Steps image (p15.setPC (base + 60#64)) 1 1 (p16.setPC (base + 64#64)) :=
    (step_andi (codeAt_fetch_at hcode (i := 15) (by rfl) (decode_andi ..) rfl)).of_state_eq
      (by dsimp only [p16, p15, p14, p13]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), and_one_mod2',
            pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  have hpre7 : Steps image s 7 7 (p16.setPC (base + 64#64)) :=
    Steps.of_eq (Steps.trans st9 (Steps.trans st10 (Steps.trans st11 (Steps.trans st12
      (Steps.trans st13 (Steps.trans st14 st15)))))) (by omega) (by omega)
  have hf16 : fetch image (p16.setPC (base + 64#64)) = some (.base (.BNE t5 zero 108#13)) :=
    codeAt_fetch_at hcode (i := 16) (by rfl) (decode_bne t5 zero 108#13 (by decide)) rfl
  have hregs_p16 : ∀ r, r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → p16.getReg r = s.getReg r := by
    intro r ht2' ht3' ht4' ht5'
    dsimp only [p16, p15, p14, p13, p12, p11]
    rw [getReg_setReg_ne _ _ _ _ ht5'.symm, getReg_setReg_ne _ _ _ _ ht4'.symm,
      getReg_setReg_ne _ _ _ _ ht4'.symm, getReg_setReg_ne _ _ _ _ ht2'.symm,
      getReg_setReg_ne _ _ _ _ ht3'.symm, getReg_setReg_ne _ _ _ _ ht3'.symm]
  have hm_p16 : ∀ wa, p16.getMem wa = s.getMem wa := by
    intro wa; dsimp only [p16, p15, p14, p13, p12, p11]; simp only [getMem_setReg]
  have hp16_t2 : p16.getReg t2 = BitVec.ofNat 64 x := by
    dsimp only [p16, p15, p14, p13]; rw [getReg_setReg_ne _ _ _ _ (by decide),
      getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
  have hp16_t3 : p16.getReg t3 = BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (3#6 : BitVec 6).toNat) := by
    dsimp only [p16, p15, p14, p13, p12]; rw [getReg_setReg_ne _ _ _ _ (by decide),
      getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
      getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
  have hp16_t4 : p16.getReg t4 = BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat) := by
    dsimp only [p16, p15]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
  by_cases hmod : x % 2 = 0
  · have ht5_0 : (p16.setPC (base + 64#64)).getReg t5 = (p16.setPC (base + 64#64)).getReg zero := by
      dsimp only [p16]; rw [getReg_setPC, getReg_setReg_eq (by decide), hmod, getReg_zero]
    have st16 : Steps image (p16.setPC (base + 64#64)) 1 1 (p16.setPC (base + 68#64)) :=
      (step_bne_not_taken hf16 ht5_0).of_state_eq (by rw [pc_setPC', setPC_setPC, add_word_const])
    refine ⟨p16.setPC (base + 68#64), Steps.of_eq (Steps.trans hpre7 st16) (by omega) (by omega),
      by simp [hmod], by simpa using hp16_t2, by simpa using hp16_t3, by simpa using hp16_t4,
      fun r h2 h3 h4 h5 => by rw [getReg_setPC, hregs_p16 r h2 h3 h4 h5],
      fun wa => by rw [getMem_setPC, hm_p16 wa]⟩
  · have hmod1 : x % 2 = 1 := by omega
    have ht5_ne : (p16.setPC (base + 64#64)).getReg t5 ≠ (p16.setPC (base + 64#64)).getReg zero := by
      dsimp only [p16]; rw [getReg_setPC, getReg_setReg_eq (by decide), hmod1, getReg_zero]; decide
    have hse108 : signExtend13 108#13 = 108#64 := signExtend13_val (by omega)
    have st16 : Steps image (p16.setPC (base + 64#64)) 1 1 (p16.setPC (base + 172#64)) :=
      (step_bne_taken hf16 ht5_ne).of_state_eq (by rw [pc_setPC', hse108, setPC_setPC, add_word_const])
    refine ⟨p16.setPC (base + 172#64), Steps.of_eq (Steps.trans hpre7 st16) (by omega) (by omega),
      by simp [hmod], by simpa using hp16_t2, by simpa using hp16_t3, by simpa using hp16_t4,
      fun r h2 h3 h4 h5 => by rw [getReg_setPC, hregs_p16 r h2 h3 h4 h5],
      fun wa => by rw [getMem_setPC, hm_p16 wa]⟩

/-- Branch 1 (`sib_merge`, insns `22..31` + `53..56`, 14 steps): `L = OCT_NODES[i]`, `R = OCT_NODES[i+1]`, `a7 += 2`, `HASH_IN[8] := hdrW1`. -/
private theorem steps_octMerge_sib {image : Image} {base : Word}
    (hcode : CodeAt image base procOctMerge)
    (s : MachineState) (i x height : Nat) (v u : Bytes 16)
    (hi : i + 1 < 16) (hx : x < 2 ^ 17) (hh : height < 2 ^ 16)
    (hpc : s.pc = base + 88#64)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (ha6 : s.getReg a6 = BitVec.ofNat 64 height)
    (ha7 : s.getReg a7 = BitVec.ofNat 64 i)
    (ht2 : s.getReg t2 = BitVec.ofNat 64 x)
    (ht4 : s.getReg t4 = BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat))
    (hv : Words16At s (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i)) v)
    (hu : Words16At s (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * (i + 1))) u) :
    ∃ s', Steps image s 14 14 s' ∧
      s'.pc = base + 228#64 ∧
      s'.getReg t2 = BitVec.ofNat 64 (x / 2) ∧
      s'.getReg a7 = BitVec.ofNat 64 (i + 2) ∧
      (∀ r, r ≠ a7 → r ≠ t2 → r ≠ t5 → r ≠ t6 → s'.getReg r = s.getReg r) ∧
      s'.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 (addr16 height) (addr16 (x / 2)) 0#16 0#16 ∧
      Words16At s' (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) v ∧
      Words16At s' (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) u ∧
      (∀ wa, wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) →
             wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 16) → wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 24) →
             wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) → wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) →
             s'.getMem wa = s.getMem wa) := by
  have hON : ADDR_OCT_NODES = 0x2420 := rfl
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hN0 := octNode_addr_eq i (by omega)
  have hN1 := octNode_addr8_eq i (by omega)
  have hN2 := octNode_addr16_eq i hi
  have hN3 := octNode_addr24_eq i hi
  have hN0_toNat : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i)).toNat = ADDR_OCT_NODES + 16 * i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hN1_toNat : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i) + 8#64).toNat = ADDR_OCT_NODES + 16 * i + 8 := by
    rw [BitVec.toNat_add, hN0_toNat, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
  have hN2_toNat : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * (i + 1))).toNat = ADDR_OCT_NODES + 16 * (i + 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hN3_toNat : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * (i + 1)) + 8#64).toNat = ADDR_OCT_NODES + 16 * (i + 1) + 8 := by
    rw [BitVec.toNat_add, hN2_toNat, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
  have hcodeL : CodeAt image (base + 88#64) [ld t6 t4 0x420#12, sd gp t6 16#12, ld t6 t4 0x428#12, sd gp t6 24#12] := by
    have h := codeAt_slice (pre := procOctMerge.take 22)
      (mid := [ld t6 t4 0x420#12, sd gp t6 16#12, ld t6 t4 0x428#12, sd gp t6 24#12])
      (post := procOctMerge.drop 26) (by simpa [procOctMerge, hashScratch] using hcode)
    simpa [procOctMerge] using h
  have hdisjL : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 ≠ s.getReg t4 + signExtend12 0x428#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [ht4, hN1, hN1_toNat, show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12).toNat = 0x2010 by decide] at ht; omega
  obtain ⟨s26, hCL, hpc26, hreg26, hm26_0, hm26_1, hmem26⟩ :=
    steps_copy16_base_to_gp (r := t6) (src := t4) ⟨by decide, by decide, by decide⟩ hcodeL s hpc hgp
      (by rw [ht4, hN0, hN0_toNat]; omega) (by rw [ht4, hN1, hN1_toNat]; omega)
      (by decide) (by decide) hdisjL (by decide)
  have hpc26' : s26.pc = base + 104#64 := by rw [hpc26, add_word_const]
  have hs26_gp : s26.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hreg26 gp (by decide), hgp]
  have hs26_t4 : s26.getReg t4 = BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat) := by
    rw [hreg26 t4 (by decide), ht4]
  have hcodeR : CodeAt image (base + 104#64) [ld t6 t4 0x430#12, sd gp t6 32#12, ld t6 t4 0x438#12, sd gp t6 40#12] := by
    have h := codeAt_slice (pre := procOctMerge.take 26)
      (mid := [ld t6 t4 0x430#12, sd gp t6 32#12, ld t6 t4 0x438#12, sd gp t6 40#12])
      (post := procOctMerge.drop 30) (by simpa [procOctMerge, hashScratch] using hcode)
    simpa [procOctMerge] using h
  have hdisjR : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12 ≠ s26.getReg t4 + signExtend12 0x438#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [hs26_t4, hN3, hN3_toNat, show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12).toNat = 0x2020 by decide] at ht; omega
  obtain ⟨s30, hCR, hpc30, hreg30, hm30_0, hm30_1, hmem30⟩ :=
    steps_copy16_base_to_gp (r := t6) (src := t4) ⟨by decide, by decide, by decide⟩ hcodeR s26 hpc26' hs26_gp
      (by rw [hs26_t4, hN2, hN2_toNat]; omega) (by rw [hs26_t4, hN3, hN3_toNat]; omega)
      (by decide) (by decide) hdisjR (by decide)
  have hpc30' : s30.pc = base + 120#64 := by rw [hpc30, add_word_const]
  have ha7_30 : s30.getReg a7 + signExtend12 2#12 = BitVec.ofNat 64 (i + 2) := by
    rw [hreg30 a7 (by decide), hreg26 a7 (by decide), ha7, show signExtend12 2#12 = 2#64 by decide, ← BitVec.ofNat_add]
  let s31 := (s30.setReg a7 (BitVec.ofNat 64 (i + 2))).setPC (base + 124#64)
  have st30 : Steps image s30 1 1 s31 :=
    (step_addi (codeAt_fetch_at hcode (i := 30) (by rfl) (decode_addi a7 a7 2#12) (by simpa using hpc30'))).of_state_eq
      (by rw [ha7_30, hpc30', add_word_const])
  let s53 := (s30.setReg a7 (BitVec.ofNat 64 (i + 2))).setPC (base + 212#64)
  have st31 : Steps image s31 1 1 s53 :=
    (step_jal (codeAt_fetch_at hcode (i := 31) (by rfl) (decode_jal zero 88#21 (by decide)) rfl)).of_state_eq
      (by dsimp only [s53, s31]; rw [setReg_zero, pc_setPC', signExtend21_val (by omega), setPC_setPC, add_word_const])
  obtain ⟨s', hHdr, hpc', ht2', hreg', hw8', hmem'⟩ :=
    steps_octMerge_hdr hcode s53 x height hx hh rfl
      (by dsimp only [s53]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hreg30 gp (by decide), hs26_gp])
      (by dsimp only [s53]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hreg30 t2 (by decide), hreg26 t2 (by decide), ht2])
      (by dsimp only [s53]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hreg30 a6 (by decide), hreg26 a6 (by decide), ha6])
  have hne_N2_16 : BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * (i + 1)) ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [hN2_toNat, show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12).toNat = 0x2010 by decide] at ht; omega
  have hne_N2_24 : BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * (i + 1)) ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [hN2_toNat, show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12).toNat = 0x2018 by decide] at ht; omega
  have hne_N3_16 : BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * (i + 1)) + 8#64 ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [hN3_toNat, show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12).toNat = 0x2010 by decide] at ht; omega
  have hne_N3_24 : BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * (i + 1)) + 8#64 ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [hN3_toNat, show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12).toNat = 0x2018 by decide] at ht; omega
  refine ⟨s', Steps.of_eq (Steps.trans hCL (Steps.trans hCR (Steps.trans st30 (Steps.trans st31 hHdr)))) (by omega) (by omega),
    hpc', ht2', ?_, ?_, hw8', ?_, ?_, ?_⟩
  · rw [hreg' a7 (by decide) (by decide)]; dsimp only [s53]; rw [getReg_setPC, getReg_setReg_eq (by decide)]
  · intro r ha7' ht2'' ht5' ht6'
    rw [hreg' r ht2'' ht5']; dsimp only [s53]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ ha7'.symm, hreg30 r ht6', hreg26 r ht6']
  · constructor
    · rw [hmem' _ (by decide)]; dsimp only [s53]; rw [getMem_setPC, getMem_setReg, hmem30 _ (by decide) (by decide),
        show BitVec.ofNat 64 (ADDR_HASH_IN + 16) = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 by decide,
        hm26_0, ht4, hN0, hv.1]
    · rw [hmem' _ (by decide)]; dsimp only [s53]; rw [getMem_setPC, getMem_setReg, hmem30 _ (by decide) (by decide),
        show BitVec.ofNat 64 (ADDR_HASH_IN + 16) + 8#64 = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 by decide,
        hm26_1, ht4, hN1, hv.2]
  · constructor
    · rw [hmem' _ (by decide)]; dsimp only [s53]; rw [getMem_setPC, getMem_setReg,
        show BitVec.ofNat 64 (ADDR_HASH_IN + 32) = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12 by decide,
        hm30_0, hs26_t4, hN2, hmem26 _ hne_N2_16 hne_N2_24, hu.1]
    · rw [hmem' _ (by decide)]; dsimp only [s53]; rw [getMem_setPC, getMem_setReg,
        show BitVec.ofNat 64 (ADDR_HASH_IN + 32) + 8#64 = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 40#12 by decide,
        hm30_1, hs26_t4, hN3, hmem26 _ hne_N3_16 hne_N3_24, hu.2]
  · intro wa h8 h16 h24 h32 h40
    have h16' : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 := by rwa [show BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 16) by decide]
    have h24' : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 := by rwa [show BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 24) by decide]
    have h32' : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12 := by rwa [show BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 32) by decide]
    have h40' : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 40#12 := by rwa [show BitVec.ofNat 64 SCRATCH_BASE + signExtend12 40#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 40) by decide]
    rw [hmem' wa h8]; dsimp only [s53]; rw [getMem_setPC, getMem_setReg, hmem30 wa h32' h40', hmem26 wa h16' h24']

/-- Branch 2 (`even_auth`, insns `32..42` + `53..56`, 15 steps): `L = OCT_NODES[i]`, `R = mem[a3]`, `a3 += 16`, `a7 += 1`, `HASH_IN[8] := hdrW1`. -/
private theorem steps_octMerge_evenAuth {image : Image} {base : Word}
    (hcode : CodeAt image base procOctMerge)
    (s : MachineState) (i x height : Nat) (v a : Bytes 16) (authPtr : Word)
    (hi : i < 16) (hx : x < 2 ^ 17) (hh : height < 2 ^ 16)
    (hal : authPtr.toNat % 8 = 0) (hptr : authPtr.toNat + 16 ≤ ADDR_HASH_IN)
    (hpc : s.pc = base + 128#64)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (ha3 : s.getReg a3 = authPtr)
    (ha6 : s.getReg a6 = BitVec.ofNat 64 height)
    (ha7 : s.getReg a7 = BitVec.ofNat 64 i)
    (ht2 : s.getReg t2 = BitVec.ofNat 64 x)
    (ht4 : s.getReg t4 = BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat))
    (hv : Words16At s (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i)) v)
    (ha : Words16At s authPtr a) :
    ∃ s', Steps image s 15 15 s' ∧
      s'.pc = base + 228#64 ∧
      s'.getReg t2 = BitVec.ofNat 64 (x / 2) ∧
      s'.getReg a3 = authPtr + 16#64 ∧
      s'.getReg a7 = BitVec.ofNat 64 (i + 1) ∧
      (∀ r, r ≠ a3 → r ≠ a7 → r ≠ t2 → r ≠ t5 → r ≠ t6 → s'.getReg r = s.getReg r) ∧
      s'.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 (addr16 height) (addr16 (x / 2)) 0#16 0#16 ∧
      Words16At s' (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) v ∧
      Words16At s' (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) a ∧
      (∀ wa, wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) →
             wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 16) → wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 24) →
             wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) → wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) →
             s'.getMem wa = s.getMem wa) := by
  have hON : ADDR_OCT_NODES = 0x2420 := rfl
  have hHI : ADDR_HASH_IN = 0x2000 := rfl
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hN0 := octNode_addr_eq i hi
  have hN1 := octNode_addr8_eq i hi
  have hN0_toNat : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i)).toNat = ADDR_OCT_NODES + 16 * i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hN1_toNat : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i) + 8#64).toNat = ADDR_OCT_NODES + 16 * i + 8 := by
    rw [BitVec.toNat_add, hN0_toNat, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
  have hA8_toNat : (authPtr + signExtend12 8#12).toNat = authPtr.toNat + 8 := by
    rw [signExtend12_val (by omega), BitVec.toNat_add, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
  have hcodeL : CodeAt image (base + 128#64) [ld t6 t4 0x420#12, sd gp t6 16#12, ld t6 t4 0x428#12, sd gp t6 24#12] := by
    have h := codeAt_slice (pre := procOctMerge.take 32)
      (mid := [ld t6 t4 0x420#12, sd gp t6 16#12, ld t6 t4 0x428#12, sd gp t6 24#12])
      (post := procOctMerge.drop 36) (by simpa [procOctMerge, hashScratch] using hcode)
    simpa [procOctMerge] using h
  have hdisjL : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 ≠ s.getReg t4 + signExtend12 0x428#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [ht4, hN1, hN1_toNat, show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12).toNat = 0x2010 by decide] at ht; omega
  obtain ⟨s36, hCL, hpc36, hreg36, hm36_0, hm36_1, hmem36⟩ :=
    steps_copy16_base_to_gp (r := t6) (src := t4) ⟨by decide, by decide, by decide⟩ hcodeL s hpc hgp
      (by rw [ht4, hN0, hN0_toNat]; omega) (by rw [ht4, hN1, hN1_toNat]; omega)
      (by decide) (by decide) hdisjL (by decide)
  have hpc36' : s36.pc = base + 144#64 := by rw [hpc36, add_word_const]
  have hs36_gp : s36.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hreg36 gp (by decide), hgp]
  have hs36_a3 : s36.getReg a3 = authPtr := by rw [hreg36 a3 (by decide), ha3]
  have hcodeR : CodeAt image (base + 144#64) [ld t6 a3 0#12, sd gp t6 32#12, ld t6 a3 8#12, sd gp t6 40#12] := by
    have h := codeAt_slice (pre := procOctMerge.take 36)
      (mid := [ld t6 a3 0#12, sd gp t6 32#12, ld t6 a3 8#12, sd gp t6 40#12])
      (post := procOctMerge.drop 40) (by simpa [procOctMerge, hashScratch] using hcode)
    simpa [procOctMerge] using h
  have hdisjR : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12 ≠ s36.getReg a3 + signExtend12 8#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [hs36_a3, hA8_toNat, show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12).toNat = 0x2020 by decide] at ht; omega
  obtain ⟨s40, hCR, hpc40, hreg40, hm40_0, hm40_1, hmem40⟩ :=
    steps_copy16_base_to_gp (r := t6) (src := a3) ⟨by decide, by decide, by decide⟩ hcodeR s36 hpc36' hs36_gp
      (by rw [hs36_a3, signExtend12_zero, BitVec.add_zero]; exact ⟨hal, by omega⟩)
      (by rw [hs36_a3, hA8_toNat]; omega) (by decide) (by decide) hdisjR (by decide)
  have hpc40' : s40.pc = base + 160#64 := by rw [hpc40, add_word_const]
  have ha3_40 : s40.getReg a3 + signExtend12 16#12 = authPtr + 16#64 := by
    rw [hreg40 a3 (by decide), hs36_a3, show signExtend12 16#12 = 16#64 by decide]
  let p41 := s40.setReg a3 (authPtr + 16#64)
  have st40 : Steps image s40 1 1 (p41.setPC (base + 164#64)) :=
    (step_addi (codeAt_fetch_at hcode (i := 40) (by rfl) (decode_addi a3 a3 16#12) (by simpa using hpc40'))).of_state_eq
      (by rw [ha3_40, hpc40', add_word_const])
  have ha7_41 : p41.getReg a7 + signExtend12 1#12 = BitVec.ofNat 64 (i + 1) := by
    dsimp only [p41]; rw [getReg_setReg_ne _ _ _ _ (by decide), hreg40 a7 (by decide), hreg36 a7 (by decide),
      ha7, signExtend12_one, ← BitVec.ofNat_add]
  let p42 := p41.setReg a7 (BitVec.ofNat 64 (i + 1))
  have st41 : Steps image (p41.setPC (base + 164#64)) 1 1 (p42.setPC (base + 168#64)) :=
    (step_addi (codeAt_fetch_at hcode (i := 41) (by rfl) (decode_addi a7 a7 1#12) rfl)).of_state_eq
      (by dsimp only [p42]; rw [getReg_setPC, ha7_41, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  let s53 := p42.setPC (base + 212#64)
  have st42 : Steps image (p42.setPC (base + 168#64)) 1 1 s53 :=
    (step_jal (codeAt_fetch_at hcode (i := 42) (by rfl) (decode_jal zero 44#21 (by decide)) rfl)).of_state_eq
      (by dsimp only [s53]; rw [setReg_zero, pc_setPC', signExtend21_val (by omega), setPC_setPC, add_word_const])
  obtain ⟨s', hHdr, hpc', ht2', hreg', hw8', hmem'⟩ :=
    steps_octMerge_hdr hcode s53 x height hx hh rfl
      (by dsimp only [s53, p42, p41]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hreg40 gp (by decide), hs36_gp])
      (by dsimp only [s53, p42, p41]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hreg40 t2 (by decide), hreg36 t2 (by decide), ht2])
      (by dsimp only [s53, p42, p41]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hreg40 a6 (by decide), hreg36 a6 (by decide), ha6])
  have hne_A0_16 : authPtr ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12).toNat = 0x2010 by decide] at ht; omega
  have hne_A0_24 : authPtr ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12).toNat = 0x2018 by decide] at ht; omega
  have hne_A1_16 : authPtr + 8#64 ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12).toNat = 0x2010 by decide] at ht
    have h8 : (authPtr + 8#64).toNat = authPtr.toNat + 8 := by simpa [signExtend12_val (by omega : 8 < 2048)] using hA8_toNat
    omega
  have hne_A1_24 : authPtr + 8#64 ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12).toNat = 0x2018 by decide] at ht
    have h8 : (authPtr + 8#64).toNat = authPtr.toNat + 8 := by simpa [signExtend12_val (by omega : 8 < 2048)] using hA8_toNat
    omega
  refine ⟨s', Steps.of_eq (Steps.trans hCL (Steps.trans hCR (Steps.trans st40 (Steps.trans st41 (Steps.trans st42 hHdr))))) (by omega) (by omega),
    hpc', ht2', ?_, ?_, ?_, hw8', ?_, ?_, ?_⟩
  · rw [hreg' a3 (by decide) (by decide)]; dsimp only [s53, p42, p41]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
  · rw [hreg' a7 (by decide) (by decide)]; dsimp only [s53, p42]; rw [getReg_setPC, getReg_setReg_eq (by decide)]
  · intro r ha3' ha7' ht2'' ht5' ht6'
    rw [hreg' r ht2'' ht5']; dsimp only [s53, p42, p41]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ ha7'.symm, getReg_setReg_ne _ _ _ _ ha3'.symm, hreg40 r ht6', hreg36 r ht6']
  · constructor
    · rw [hmem' _ (by decide)]; dsimp only [s53, p42, p41]; rw [getMem_setPC, getMem_setReg, getMem_setReg, hmem40 _ (by decide) (by decide),
        show BitVec.ofNat 64 (ADDR_HASH_IN + 16) = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 by decide,
        hm36_0, ht4, hN0, hv.1]
    · rw [hmem' _ (by decide)]; dsimp only [s53, p42, p41]; rw [getMem_setPC, getMem_setReg, getMem_setReg, hmem40 _ (by decide) (by decide),
        show BitVec.ofNat 64 (ADDR_HASH_IN + 16) + 8#64 = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 by decide,
        hm36_1, ht4, hN1, hv.2]
  · constructor
    · rw [hmem' _ (by decide)]; dsimp only [s53, p42, p41]; rw [getMem_setPC, getMem_setReg, getMem_setReg,
        show BitVec.ofNat 64 (ADDR_HASH_IN + 32) = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12 by decide,
        hm40_0, hs36_a3, signExtend12_zero, BitVec.add_zero, hmem36 _ hne_A0_16 hne_A0_24, ha.1]
    · rw [hmem' _ (by decide)]; dsimp only [s53, p42, p41]; rw [getMem_setPC, getMem_setReg, getMem_setReg,
        show BitVec.ofNat 64 (ADDR_HASH_IN + 32) + 8#64 = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 40#12 by decide,
        hm40_1, hs36_a3, signExtend12_val (by omega : 8 < 2048), hmem36 _ hne_A1_16 hne_A1_24, ha.2]
  · intro wa h8 h16 h24 h32 h40
    have h16' : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 := by rwa [show BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 16) by decide]
    have h24' : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 := by rwa [show BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 24) by decide]
    have h32' : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12 := by rwa [show BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 32) by decide]
    have h40' : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 40#12 := by rwa [show BitVec.ofNat 64 SCRATCH_BASE + signExtend12 40#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 40) by decide]
    rw [hmem' wa h8]; dsimp only [s53, p42, p41]; rw [getMem_setPC, getMem_setReg, getMem_setReg, hmem40 wa h32' h40', hmem36 wa h16' h24']

/-- Branch 3 (`odd_auth`, insns `43..52` + `53..56`, 14 steps): `L = mem[a3]`, `R = OCT_NODES[i]`, `a3 += 16`, `a7 += 1`, `HASH_IN[8] := hdrW1`. -/
private theorem steps_octMerge_oddAuth {image : Image} {base : Word}
    (hcode : CodeAt image base procOctMerge)
    (s : MachineState) (i x height : Nat) (v a : Bytes 16) (authPtr : Word)
    (hi : i < 16) (hx : x < 2 ^ 17) (hh : height < 2 ^ 16)
    (hal : authPtr.toNat % 8 = 0) (hptr : authPtr.toNat + 16 ≤ ADDR_HASH_IN)
    (hpc : s.pc = base + 172#64)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (ha3 : s.getReg a3 = authPtr)
    (ha6 : s.getReg a6 = BitVec.ofNat 64 height)
    (ha7 : s.getReg a7 = BitVec.ofNat 64 i)
    (ht2 : s.getReg t2 = BitVec.ofNat 64 x)
    (ht4 : s.getReg t4 = BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat))
    (hv : Words16At s (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i)) v)
    (ha : Words16At s authPtr a) :
    ∃ s', Steps image s 14 14 s' ∧
      s'.pc = base + 228#64 ∧
      s'.getReg t2 = BitVec.ofNat 64 (x / 2) ∧
      s'.getReg a3 = authPtr + 16#64 ∧
      s'.getReg a7 = BitVec.ofNat 64 (i + 1) ∧
      (∀ r, r ≠ a3 → r ≠ a7 → r ≠ t2 → r ≠ t5 → r ≠ t6 → s'.getReg r = s.getReg r) ∧
      s'.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 (addr16 height) (addr16 (x / 2)) 0#16 0#16 ∧
      Words16At s' (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) a ∧
      Words16At s' (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) v ∧
      (∀ wa, wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) →
             wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 16) → wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 24) →
             wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) → wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) →
             s'.getMem wa = s.getMem wa) := by
  have hON : ADDR_OCT_NODES = 0x2420 := rfl
  have hHI : ADDR_HASH_IN = 0x2000 := rfl
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hN0 := octNode_addr_eq i hi
  have hN1 := octNode_addr8_eq i hi
  have hN0_toNat : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i)).toNat = ADDR_OCT_NODES + 16 * i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hN1_toNat : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i) + 8#64).toNat = ADDR_OCT_NODES + 16 * i + 8 := by
    rw [BitVec.toNat_add, hN0_toNat, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
  have hA8_toNat : (authPtr + signExtend12 8#12).toNat = authPtr.toNat + 8 := by
    rw [signExtend12_val (by omega), BitVec.toNat_add, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
  have hcodeL : CodeAt image (base + 172#64) [ld t6 a3 0#12, sd gp t6 16#12, ld t6 a3 8#12, sd gp t6 24#12] := by
    have h := codeAt_slice (pre := procOctMerge.take 43)
      (mid := [ld t6 a3 0#12, sd gp t6 16#12, ld t6 a3 8#12, sd gp t6 24#12])
      (post := procOctMerge.drop 47) (by simpa [procOctMerge, hashScratch] using hcode)
    simpa [procOctMerge] using h
  have hdisjL : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 ≠ s.getReg a3 + signExtend12 8#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [ha3, hA8_toNat, show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12).toNat = 0x2010 by decide] at ht; omega
  obtain ⟨s47, hCL, hpc47, hreg47, hm47_0, hm47_1, hmem47⟩ :=
    steps_copy16_base_to_gp (r := t6) (src := a3) ⟨by decide, by decide, by decide⟩ hcodeL s hpc hgp
      (by rw [ha3, signExtend12_zero, BitVec.add_zero]; exact ⟨hal, by omega⟩)
      (by rw [ha3, hA8_toNat]; omega) (by decide) (by decide) hdisjL (by decide)
  have hpc47' : s47.pc = base + 188#64 := by rw [hpc47, add_word_const]
  have hs47_gp : s47.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hreg47 gp (by decide), hgp]
  have hs47_t4 : s47.getReg t4 = BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (4#6 : BitVec 6).toNat) := by
    rw [hreg47 t4 (by decide), ht4]
  have hcodeR : CodeAt image (base + 188#64) [ld t6 t4 0x420#12, sd gp t6 32#12, ld t6 t4 0x428#12, sd gp t6 40#12] := by
    have h := codeAt_slice (pre := procOctMerge.take 47)
      (mid := [ld t6 t4 0x420#12, sd gp t6 32#12, ld t6 t4 0x428#12, sd gp t6 40#12])
      (post := procOctMerge.drop 51) (by simpa [procOctMerge, hashScratch] using hcode)
    simpa [procOctMerge] using h
  have hdisjR : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12 ≠ s47.getReg t4 + signExtend12 0x428#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [hs47_t4, hN1, hN1_toNat, show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12).toNat = 0x2020 by decide] at ht; omega
  obtain ⟨s51, hCR, hpc51, hreg51, hm51_0, hm51_1, hmem51⟩ :=
    steps_copy16_base_to_gp (r := t6) (src := t4) ⟨by decide, by decide, by decide⟩ hcodeR s47 hpc47' hs47_gp
      (by rw [hs47_t4, hN0, hN0_toNat]; omega) (by rw [hs47_t4, hN1, hN1_toNat]; omega)
      (by decide) (by decide) hdisjR (by decide)
  have hpc51' : s51.pc = base + 204#64 := by rw [hpc51, add_word_const]
  have ha3_51 : s51.getReg a3 + signExtend12 16#12 = authPtr + 16#64 := by
    rw [hreg51 a3 (by decide), hreg47 a3 (by decide), ha3, show signExtend12 16#12 = 16#64 by decide]
  let p52 := s51.setReg a3 (authPtr + 16#64)
  have st51 : Steps image s51 1 1 (p52.setPC (base + 208#64)) :=
    (step_addi (codeAt_fetch_at hcode (i := 51) (by rfl) (decode_addi a3 a3 16#12) (by simpa using hpc51'))).of_state_eq
      (by rw [ha3_51, hpc51', add_word_const])
  have ha7_52 : p52.getReg a7 + signExtend12 1#12 = BitVec.ofNat 64 (i + 1) := by
    dsimp only [p52]; rw [getReg_setReg_ne _ _ _ _ (by decide), hreg51 a7 (by decide), hreg47 a7 (by decide),
      ha7, signExtend12_one, ← BitVec.ofNat_add]
  let s53 := (p52.setReg a7 (BitVec.ofNat 64 (i + 1))).setPC (base + 212#64)
  have st52 : Steps image (p52.setPC (base + 208#64)) 1 1 s53 :=
    (step_addi (codeAt_fetch_at hcode (i := 52) (by rfl) (decode_addi a7 a7 1#12) rfl)).of_state_eq
      (by dsimp only [s53]; rw [getReg_setPC, ha7_52, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  obtain ⟨s', hHdr, hpc', ht2', hreg', hw8', hmem'⟩ :=
    steps_octMerge_hdr hcode s53 x height hx hh rfl
      (by dsimp only [s53, p52]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hreg51 gp (by decide), hs47_gp])
      (by dsimp only [s53, p52]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hreg51 t2 (by decide), hreg47 t2 (by decide), ht2])
      (by dsimp only [s53, p52]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hreg51 a6 (by decide), hreg47 a6 (by decide), ha6])
  have hne_N0_16 : BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i) ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [hN0_toNat, show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12).toNat = 0x2010 by decide] at ht; omega
  have hne_N0_24 : BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i) ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [hN0_toNat, show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12).toNat = 0x2018 by decide] at ht; omega
  have hne_N1_16 : BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i) + 8#64 ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [hN1_toNat, show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12).toNat = 0x2010 by decide] at ht; omega
  have hne_N1_24 : BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i) + 8#64 ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [hN1_toNat, show (BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12).toNat = 0x2018 by decide] at ht; omega
  refine ⟨s', Steps.of_eq (Steps.trans hCL (Steps.trans hCR (Steps.trans st51 (Steps.trans st52 hHdr)))) (by omega) (by omega),
    hpc', ht2', ?_, ?_, ?_, hw8', ?_, ?_, ?_⟩
  · rw [hreg' a3 (by decide) (by decide)]; dsimp only [s53, p52]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)]
  · rw [hreg' a7 (by decide) (by decide)]; dsimp only [s53]; rw [getReg_setPC, getReg_setReg_eq (by decide)]
  · intro r ha3' ha7' ht2'' ht5' ht6'
    rw [hreg' r ht2'' ht5']; dsimp only [s53, p52]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ ha7'.symm, getReg_setReg_ne _ _ _ _ ha3'.symm, hreg51 r ht6', hreg47 r ht6']
  · constructor
    · rw [hmem' _ (by decide)]; dsimp only [s53, p52]; rw [getMem_setPC, getMem_setReg, getMem_setReg, hmem51 _ (by decide) (by decide),
        show BitVec.ofNat 64 (ADDR_HASH_IN + 16) = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 by decide,
        hm47_0, ha3, signExtend12_zero, BitVec.add_zero, ha.1]
    · rw [hmem' _ (by decide)]; dsimp only [s53, p52]; rw [getMem_setPC, getMem_setReg, getMem_setReg, hmem51 _ (by decide) (by decide),
        show BitVec.ofNat 64 (ADDR_HASH_IN + 16) + 8#64 = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 by decide,
        hm47_1, ha3, signExtend12_val (by omega : 8 < 2048), ha.2]
  · constructor
    · rw [hmem' _ (by decide)]; dsimp only [s53, p52]; rw [getMem_setPC, getMem_setReg, getMem_setReg,
        show BitVec.ofNat 64 (ADDR_HASH_IN + 32) = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12 by decide,
        hm51_0, hs47_t4, hN0, hmem47 _ hne_N0_16 hne_N0_24, hv.1]
    · rw [hmem' _ (by decide)]; dsimp only [s53, p52]; rw [getMem_setPC, getMem_setReg, getMem_setReg,
        show BitVec.ofNat 64 (ADDR_HASH_IN + 32) + 8#64 = BitVec.ofNat 64 SCRATCH_BASE + signExtend12 40#12 by decide,
        hm51_1, hs47_t4, hN1, hmem47 _ hne_N1_16 hne_N1_24, hv.2]
  · intro wa h8 h16 h24 h32 h40
    have h16' : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 := by rwa [show BitVec.ofNat 64 SCRATCH_BASE + signExtend12 16#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 16) by decide]
    have h24' : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 := by rwa [show BitVec.ofNat 64 SCRATCH_BASE + signExtend12 24#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 24) by decide]
    have h32' : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12 := by rwa [show BitVec.ofNat 64 SCRATCH_BASE + signExtend12 32#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 32) by decide]
    have h40' : wa ≠ BitVec.ofNat 64 SCRATCH_BASE + signExtend12 40#12 := by rwa [show BitVec.ofNat 64 SCRATCH_BASE + signExtend12 40#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 40) by decide]
    rw [hmem' wa h8]; dsimp only [s53, p52]; rw [getMem_setPC, getMem_setReg, getMem_setReg, hmem51 wa h32' h40', hmem47 wa h16' h24']


/-! ### 5. Even sibling check, unified hash+store step, and full `exec_procOctMerge` CPS spec -/

/-- Insns `17..18` when `i + 1 = n` (2 steps -> `even_auth` at `+128`). -/
private theorem steps_octMerge_evenLast {image : Image} {base : Word}
    (hcode : CodeAt image base procOctMerge)
    (s : MachineState) (i n : Nat) (heq : i + 1 = n) (hn : n ≤ 16)
    (hpc : s.pc = base + 68#64)
    (ha4 : s.getReg a4 = BitVec.ofNat 64 n)
    (ha7 : s.getReg a7 = BitVec.ofNat 64 i) :
    ∃ s', Steps image s 2 2 s' ∧
      s'.pc = base + 128#64 ∧
      (∀ r, r ≠ t5 → s'.getReg r = s.getReg r) ∧
      (∀ wa, s'.getMem wa = s.getMem wa) := by
  let p18 := s.setReg t5 (BitVec.ofNat 64 (i + 1))
  have st17 : Steps image s 1 1 (p18.setPC (base + 72#64)) :=
    (step_addi (codeAt_fetch_at hcode (i := 17) (by rfl) (decode_addi t5 a7 1#12) (by simpa using hpc))).of_state_eq
      (by dsimp only [p18]; rw [ha7, signExtend12_one, ← BitVec.ofNat_add, hpc, add_word_const])
  have hge : BitVec.ult ((p18.setPC (base + 72#64)).getReg t5) ((p18.setPC (base + 72#64)).getReg a4) = false := by
    dsimp only [p18]; simp only [getReg_setPC]
    rw [getReg_setReg_eq (by decide), getReg_setReg_ne _ _ _ _ (by decide), ha4]
    exact bitvec_ult_ofNat_ge (by omega) (by omega) (by omega)
  have hse56 : signExtend13 56#13 = 56#64 := signExtend13_val (by omega)
  have st18 : Steps image (p18.setPC (base + 72#64)) 1 1 (p18.setPC (base + 128#64)) :=
    (step_bgeu_taken (codeAt_fetch_at hcode (i := 18) (by rfl) (decode_bgeu t5 a4 56#13 (by decide)) rfl) hge).of_state_eq
      (by rw [pc_setPC', hse56, setPC_setPC, add_word_const])
  refine ⟨p18.setPC (base + 128#64), Steps.trans st17 st18, rfl, ?_, ?_⟩
  · intro r hr; dsimp only [p18]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ hr.symm]
  · intro wa; dsimp only [p18]; rw [getMem_setPC, getMem_setReg]

/-- Insns `17..21` when `i + 1 < n` and `x % 2 = 0` (5 steps -> `+88` if `y = x + 1` else `+128`). -/
private theorem steps_octMerge_evenPair {image : Image} {base : Word}
    (hcode : CodeAt image base procOctMerge)
    (s : MachineState) (i n x y : Nat)
    (hnext : i + 1 < n) (hn : n ≤ 16) (hx : x < 2 ^ 17) (hy : y < 2 ^ 17) (hmod : x % 2 = 0)
    (hpc : s.pc = base + 68#64)
    (ha4 : s.getReg a4 = BitVec.ofNat 64 n)
    (ha7 : s.getReg a7 = BitVec.ofNat 64 i)
    (ht2 : s.getReg t2 = BitVec.ofNat 64 x)
    (ht3 : s.getReg t3 = BitVec.ofNat 64 SCRATCH_BASE + (BitVec.ofNat 64 i <<< (3#6 : BitVec 6).toNat))
    (haux1 : s.getMem (BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * (i + 1))) = BitVec.ofNat 64 y) :
    ∃ s', Steps image s 5 5 s' ∧
      s'.pc = (if y = x + 1 then base + 88#64 else base + 128#64) ∧
      (∀ r, r ≠ t5 → s'.getReg r = s.getReg r) ∧
      (∀ wa, s'.getMem wa = s.getMem wa) := by
  have hOA : ADDR_OCT_AUX = 0x2520 := rfl
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hAux8 := octAux_addr8_eq i (by omega)
  have hacc : accessValid (BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * (i + 1))) 8 = true := by
    simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : ADDR_OCT_AUX + 8 * (i + 1) < 2 ^ 64)]; omega
  let p18 := s.setReg t5 (BitVec.ofNat 64 (i + 1))
  have st17 : Steps image s 1 1 (p18.setPC (base + 72#64)) :=
    (step_addi (codeAt_fetch_at hcode (i := 17) (by rfl) (decode_addi t5 a7 1#12) (by simpa using hpc))).of_state_eq
      (by dsimp only [p18]; rw [ha7, signExtend12_one, ← BitVec.ofNat_add, hpc, add_word_const])
  have hlt : BitVec.ult ((p18.setPC (base + 72#64)).getReg t5) ((p18.setPC (base + 72#64)).getReg a4) = true := by
    dsimp only [p18]; simp only [getReg_setPC]
    rw [getReg_setReg_eq (by decide), getReg_setReg_ne _ _ _ _ (by decide), ha4]
    exact bitvec_ult_ofNat_lt (by omega) (by omega) hnext
  have st18 : Steps image (p18.setPC (base + 72#64)) 1 1 (p18.setPC (base + 76#64)) :=
    (step_bgeu_not_taken (codeAt_fetch_at hcode (i := 18) (by rfl) (decode_bgeu t5 a4 56#13 (by decide)) rfl) hlt).of_state_eq
      (by rw [pc_setPC', setPC_setPC, add_word_const])
  let p20 := p18.setReg t5 (BitVec.ofNat 64 y)
  have st19 : Steps image (p18.setPC (base + 76#64)) 1 1 (p20.setPC (base + 80#64)) :=
    (Asm.step_ld (codeAt_fetch_at hcode (i := 19) (by rfl) (decode_ld ..) rfl)
      (by dsimp only [p18]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), ht3, hAux8]; exact hacc)).of_state_eq
      (by dsimp only [p20, p18]; simp only [getReg_setPC, getMem_setPC, getMem_setReg]
          rw [getReg_setReg_ne _ _ _ _ (by decide), ht3, hAux8, haux1, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  let p21 := p20.setReg t5 (BitVec.ofNat 64 y ^^^ signExtend12 1#12)
  have st20 : Steps image (p20.setPC (base + 80#64)) 1 1 (p21.setPC (base + 84#64)) :=
    (step_xori (codeAt_fetch_at hcode (i := 20) (by rfl) (decode_xori ..) rfl)).of_state_eq
      (by dsimp only [p21, p20]; rw [getReg_setPC, getReg_setReg_eq (by decide), pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  have hpre4 : Steps image s 4 4 (p21.setPC (base + 84#64)) :=
    Steps.of_eq (Steps.trans st17 (Steps.trans st18 (Steps.trans st19 st20))) (by omega) (by omega)
  have hf21 : fetch image (p21.setPC (base + 84#64)) = some (.base (.BNE t5 t2 44#13)) :=
    codeAt_fetch_at hcode (i := 21) (by rfl) (decode_bne t5 t2 44#13 (by decide)) rfl
  have hp21_t5 : (p21.setPC (base + 84#64)).getReg t5 = BitVec.ofNat 64 y ^^^ signExtend12 1#12 := by
    dsimp only [p21]; rw [getReg_setPC, getReg_setReg_eq (by decide)]
  have hp21_t2 : (p21.setPC (base + 84#64)).getReg t2 = BitVec.ofNat 64 x := by
    dsimp only [p21, p20, p18]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
      getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ht2]
  have hregs : ∀ r, r ≠ t5 → p21.getReg r = s.getReg r := by
    intro r hr; dsimp only [p21, p20, p18]
    rw [getReg_setReg_ne _ _ _ _ hr.symm, getReg_setReg_ne _ _ _ _ hr.symm, getReg_setReg_ne _ _ _ _ hr.symm]
  have hm : ∀ wa, p21.getMem wa = s.getMem wa := by
    intro wa; dsimp only [p21, p20, p18]; simp only [getMem_setReg]
  by_cases hyx : y = x + 1
  · have heq : (p21.setPC (base + 84#64)).getReg t5 = (p21.setPC (base + 84#64)).getReg t2 := by
      rw [hp21_t5, hp21_t2]; exact (bitvec_xor1_eq_iff (by omega) (by omega) hmod).mpr hyx
    have st21 : Steps image (p21.setPC (base + 84#64)) 1 1 (p21.setPC (base + 88#64)) :=
      (step_bne_not_taken hf21 heq).of_state_eq (by rw [pc_setPC', setPC_setPC, add_word_const])
    refine ⟨p21.setPC (base + 88#64), Steps.of_eq (Steps.trans hpre4 st21) (by omega) (by omega),
      by simp [hyx], fun r hr => by rw [getReg_setPC, hregs r hr], fun wa => by rw [getMem_setPC, hm wa]⟩
  · have hne : (p21.setPC (base + 84#64)).getReg t5 ≠ (p21.setPC (base + 84#64)).getReg t2 := by
      rw [hp21_t5, hp21_t2]; intro heq; exact hyx ((bitvec_xor1_eq_iff (by omega) (by omega) hmod).mp heq)
    have hse44 : signExtend13 44#13 = 44#64 := signExtend13_val (by omega)
    have st21 : Steps image (p21.setPC (base + 84#64)) 1 1 (p21.setPC (base + 128#64)) :=
      (step_bne_taken hf21 hne).of_state_eq (by rw [pc_setPC', hse44, setPC_setPC, add_word_const])
    refine ⟨p21.setPC (base + 128#64), Steps.of_eq (Steps.trans hpre4 st21) (by omega) (by omega),
      by simp [hyx], fun r hr => by rw [getReg_setPC, hregs r hr], fun wa => by rw [getMem_setPC, hm wa]⟩

/-- Post-condition of `procOctMerge`: returns to `ra`, places final Octopus list in
`OCT_AUX[0..len)` and `OCT_NODES[0..len)`, preserves `gp, sp, ra, s0..s11`, and preserves
all memory outside `{HASH_IN[0..64), HASH_OUT[0..32), OCT_NODES[0..256), OCT_AUX[0..128)}`
(in particular preserving all `< 0x2000` input bytes, `CUR_NODE`, `DIGEST`, `OCT_IDX`, `WOTS_PK`). -/
def PostOctMerge (s s' : MachineState) (top : List (Nat × Bytes 16)) : Prop :=
  s'.pc = s.getReg ra ∧
  (∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ a3 → r ≠ a4 → r ≠ a5 → r ≠ a6 → r ≠ a7 →
        r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 →
        s'.getReg r = s.getReg r) ∧
  OctBufAt s' 0 top ∧
  (∀ wa : Word,
    (wa.toNat < ADDR_HASH_IN ∨
     (ADDR_HASH_IN + 64 ≤ wa.toNat ∧ wa.toNat < ADDR_HASH_OUT) ∨
     (ADDR_HASH_OUT + 32 ≤ wa.toNat ∧ wa.toNat < ADDR_OCT_NODES) ∨
     ADDR_OCT_AUX + 128 ≤ wa.toNat) →
    s'.getMem wa = s.getMem wa)

/-- Frame predicate preserved by every step inside `procOctMerge`. -/
def OctMergeFrame (s0 s : MachineState) : Prop :=
  (∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ a3 → r ≠ a4 → r ≠ a5 → r ≠ a6 → r ≠ a7 →
        r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 → r ≠ t6 →
        s.getReg r = s0.getReg r) ∧
  (∀ wa : Word,
    (wa.toNat < ADDR_HASH_IN ∨
     (ADDR_HASH_IN + 64 ≤ wa.toNat ∧ wa.toNat < ADDR_HASH_OUT) ∨
     (ADDR_HASH_OUT + 32 ≤ wa.toNat ∧ wa.toNat < ADDR_OCT_NODES) ∨
     ADDR_OCT_AUX + 128 ≤ wa.toNat) →
    s.getMem wa = s0.getMem wa)

/-- Unified `hashScratch` (insns 57..61) + `steps_octMerge_store` (insns 62..72) transition
from `base + 228#64` back to `base + 36#64` (`16` fuel, `145` cycles, `1` compression). -/
private theorem exec_octMerge_hash_and_store {image : Image} {base : Word}
    (hcode : CodeAt image base procOctMerge)
    (pos : BitVec 43) (height x w i' n remLvl : Nat) (L R : Bytes 16)
    (acc nextRem : List (Nat × Bytes 16)) (authPtr' : Word) (auth' : List (Bytes 16))
    (s0 s57 : MachineState) (fuel maxRestCyc : Nat)
    (hfuel : 16 ≤ fuel)
    (hw_lt : w < i') (hi'_le : i' + nextRem.length = n) (hn : n ≤ 16)
    (hacc_len : acc.length = w)
    (hal' : authPtr'.toNat % 8 = 0) (hptr' : authPtr'.toNat + 16 * auth'.length ≤ ADDR_HASH_IN)
    (hpc57 : s57.pc = base + 228#64)
    (hgp57 : s57.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (ha3_57 : s57.getReg a3 = authPtr')
    (ha4_57 : s57.getReg a4 = BitVec.ofNat 64 n)
    (ha5_57 : s57.getReg a5 = BitVec.ofNat 64 remLvl)
    (ha6_57 : s57.getReg a6 = BitVec.ofNat 64 height)
    (ha7_57 : s57.getReg a7 = BitVec.ofNat 64 i')
    (ht1_57 : s57.getReg t1 = BitVec.ofNat 64 w)
    (ht2_57 : s57.getReg t2 = BitVec.ofNat 64 (x / 2))
    (hframe57 : OctMergeFrame s0 s57)
    (hw0 : s57.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_CP_NODE 0#8 (pos48 pos))
    (hw1 : s57.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 (addr16 height) (addr16 (x / 2)) 0#16 0#16)
    (hL : Words16At s57 (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) L)
    (hR : Words16At s57 (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) R)
    (hz6 : s57.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64)
    (hz7 : s57.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64)
    (hacc : OctBufAt s57 0 acc)
    (hrem : OctBufAt s57 i' nextRem)
    (hauth' : AuthListAt s57 authPtr' auth')
    (cont : Bytes 16 → OracleComp HashSpec (Exit × Nat))
    (hcont : ∀ (p : Bytes 16) (sNext : MachineState),
      sNext.pc = base + 36#64 →
      sNext.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      sNext.getReg a3 = authPtr' →
      sNext.getReg a4 = BitVec.ofNat 64 n →
      sNext.getReg a5 = BitVec.ofNat 64 remLvl →
      sNext.getReg a6 = BitVec.ofNat 64 height →
      sNext.getReg a7 = BitVec.ofNat 64 i' →
      sNext.getReg t1 = BitVec.ofNat 64 (w + 1) →
      OctMergeFrame s0 sNext →
      sNext.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_CP_NODE 0#8 (pos48 pos) →
      sNext.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64 →
      sNext.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64 →
      OctBufAt sNext 0 (acc ++ [(x / 2, p)]) →
      OctBufAt sNext i' nextRem →
      AuthListAt sNext authPtr' auth' →
      ExecMatches image (fuel - 16) sNext (cont p) maxRestCyc) :
    ExecMatches image fuel s57
      (hashCpNode pos height (x / 2) L R >>= fun p =>
        (fun r => (r.1, 1 + r.2)) <$> cont p)
      (145 + maxRestCyc) := by
  have hcodeH : CodeAt image (base + 228#64) (hashScratch 0#12 64#12 0x180#12) := by
    have h := codeAt_slice (pre := procOctMerge.take 57) (mid := hashScratch 0#12 64#12 0x180#12)
      (post := procOctMerge.drop 62) (by simpa [procOctMerge, hashScratch] using hcode)
    simpa [procOctMerge] using h
  let q := qCpNode (pos48 pos) (addr16 height) (addr16 (x / 2)) L R
  have hspec :
      (hashCpNode pos height (x / 2) L R >>= fun p => (fun r => (r.1, 1 + r.2)) <$> cont p) =
      ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= fun ans =>
        (fun r => (r.1, q.blocks + r.2)) <$> cont (trunc128 ans)) := by
    simp only [hashCpNode, q, blocks_qCpNode, bind_map_left]
  have hOQ : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
  have hblk : q.blocks = 1 := blocks_qCpNode ..
  have hq : hashInput (((((s57.setReg a0 (s57.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s57.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (base + 228#64 + 16#64)) = q := by
    apply hashInput_qCpNode
    · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
        getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hgp57]; decide
    · rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
        getReg_setReg_eq (by decide)]; decide
    · simp only [getMem_setPC, getMem_setReg]; exact hw0
    · simp only [getMem_setPC, getMem_setReg]; exact hw1
    · exact ⟨by simp only [getMem_setPC, getMem_setReg]; exact hL.1,
             by simp only [getMem_setPC, getMem_setReg]; exact hL.2⟩
    · exact ⟨by simp only [getMem_setPC, getMem_setReg]; exact hR.1,
             by simp only [getMem_setPC, getMem_setReg]; exact hR.2⟩
    · simp only [getMem_setPC, getMem_setReg]; exact hz6
    · simp only [getMem_setPC, getMem_setReg]; exact hz7
  refine ((ExecMatches.of_hashScratch (maxCyc := 11 + maxRestCyc) (by omega : 5 ≤ fuel) hcodeH hpc57
    (by rw [hgp57]; decide) (by decide) (by rw [hgp57]; decide)
    (by rw [hgp57]; decide) (by rw [hgp57]; decide) hq ?_).of_spec_eq hspec.symm).mono_cycles
    (by rw [hOQ, hblk]; omega)
  intro ans
  set sH4 := ((((s57.setReg a0 (s57.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2 (s57.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (base + 228#64 + 16#64)
  set s62 := writeHash sH4 ans
  have hsH4_a2 : sH4.getReg a2 = BitVec.ofNat 64 ADDR_HASH_OUT := by
    simp only [sH4, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hgp57]; decide
  have hs62_pc : s62.pc = base + 248#64 := by simp only [s62, pc_writeHash, sH4, pc_setPC', add_word_const]
  have hs62_reg : ∀ r, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → s62.getReg r = s57.getReg r := by
    intro r ha0 ha1 ha2 ht0'
    simp only [s62, getReg_writeHash, sH4, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ ht0'.symm, getReg_setReg_ne _ _ _ _ ha2.symm,
      getReg_setReg_ne _ _ _ _ ha1.symm, getReg_setReg_ne _ _ _ _ ha0.symm]
  have hs62_out : Words16At s62 (BitVec.ofNat 64 ADDR_HASH_OUT) (trunc128 ans) := by
    have h := words16At_of_writeHash sH4 ans (by rw [hsH4_a2]; decide); rwa [hsH4_a2] at h
  have hw_16 : w < 16 := by omega
  obtain ⟨sNext, hSt, hpcN, ht1N, hregN, hAuxW, hNodeW, hmemN⟩ :=
    steps_octMerge_store hcode s62 w (x / 2) (trunc128 ans) hw_16 hs62_pc
      (by rw [hs62_reg gp (by decide) (by decide) (by decide) (by decide), hgp57])
      (by rw [hs62_reg t1 (by decide) (by decide) (by decide) (by decide), ht1_57])
      (by rw [hs62_reg t2 (by decide) (by decide) (by decide) (by decide), ht2_57])
      hs62_out
  refine (ExecMatches.of_steps (maxCyc := maxRestCyc) (by omega : 11 ≤ fuel - 5) hSt ?_).mono_cycles (by omega)
  have hOA : ADDR_OCT_AUX = 0x2520 := rfl
  have hON : ADDR_OCT_NODES = 0x2420 := rfl
  have hHI : ADDR_HASH_IN = 0x2000 := rfl
  have hHO : ADDR_HASH_OUT = 0x2180 := rfl
  have hmem_pres : ∀ wa : Word,
      (wa.toNat < ADDR_HASH_OUT ∨ ADDR_HASH_OUT + 32 ≤ wa.toNat) →
      wa ≠ BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * w) →
      wa ≠ BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w) →
      wa ≠ BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w) + 8#64 →
      sNext.getMem wa = s57.getMem wa := by
    intro wa houtO h1 h2 h3
    rw [hmemN wa h1 h2 h3]; simp only [s62]
    rw [getMem_writeHash_hashOut_frame hsH4_a2 houtO]; simp only [sH4, getMem_setPC, getMem_setReg]
  have htoAuxW : (BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * w)).toNat = ADDR_OCT_AUX + 8 * w := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htoN0W : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w)).toNat = ADDR_OCT_NODES + 16 * w := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htoN1W : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * w) + 8#64).toNat = ADDR_OCT_NODES + 16 * w + 8 := by
    rw [BitVec.toNat_add, htoN0W, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
  have hmem_of_toNat : ∀ wa : Word,
      (wa.toNat < ADDR_HASH_OUT ∨ ADDR_HASH_OUT + 32 ≤ wa.toNat) →
      wa.toNat ≠ ADDR_OCT_AUX + 8 * w →
      wa.toNat ≠ ADDR_OCT_NODES + 16 * w →
      wa.toNat ≠ ADDR_OCT_NODES + 16 * w + 8 →
      sNext.getMem wa = s57.getMem wa := by
    intro wa hO h1 h2 h3
    exact hmem_pres wa hO
      (fun h => h1 (by rw [h, htoAuxW]))
      (fun h => h2 (by rw [h, htoN0W]))
      (fun h => h3 (by rw [h, htoN1W]))
  have hf_eq : fuel - 5 - 11 = fuel - 16 := by omega
  rw [hf_eq]
  refine hcont (trunc128 ans) sNext hpcN
    (by rw [hregN gp (by decide) (by decide) (by decide) (by decide), hs62_reg gp (by decide) (by decide) (by decide) (by decide), hgp57])
    (by rw [hregN a3 (by decide) (by decide) (by decide) (by decide), hs62_reg a3 (by decide) (by decide) (by decide) (by decide), ha3_57])
    (by rw [hregN a4 (by decide) (by decide) (by decide) (by decide), hs62_reg a4 (by decide) (by decide) (by decide) (by decide), ha4_57])
    (by rw [hregN a5 (by decide) (by decide) (by decide) (by decide), hs62_reg a5 (by decide) (by decide) (by decide) (by decide), ha5_57])
    (by rw [hregN a6 (by decide) (by decide) (by decide) (by decide), hs62_reg a6 (by decide) (by decide) (by decide) (by decide), ha6_57])
    (by rw [hregN a7 (by decide) (by decide) (by decide) (by decide), hs62_reg a7 (by decide) (by decide) (by decide) (by decide), ha7_57])
    ht1N ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · constructor
    · intro r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6
      rw [hregN r ht1 ht3 ht4 ht6, hs62_reg r ha0 ha1 ha2 ht0,
        hframe57.1 r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6]
    · intro wa hout
      rw [hmem_of_toNat wa (by omega) (by omega) (by omega) (by omega), hframe57.2 wa hout]
  · rw [hmem_of_toNat _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), hw0]
  · rw [hmem_of_toNat _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), hz6]
  · rw [hmem_of_toNat _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), hz7]
  · intro j hj
    simp only [Nat.zero_add] at *
    by_cases hlt : j < acc.length
    · have hget : (acc ++ [(x / 2, trunc128 ans)])[j]'hj = acc[j]'hlt := List.getElem_append_left hlt
      rw [hget]
      have ha := hacc j hlt; simp only [Nat.zero_add] at ha
      refine ⟨?_, ?_, ?_⟩
      · rw [hmem_of_toNat _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), ha.1]
      · rw [hmem_of_toNat _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), ha.2.1]
      · have ht1 : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * j) + 8#64).toNat = ADDR_OCT_NODES + 16 * j + 8 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : Word).toNat = 8 by decide,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmem_of_toNat _ (by rw [ht1]; omega) (by rw [ht1]; omega) (by rw [ht1]; omega) (by rw [ht1]; omega), ha.2.2]
    · have hjw : j = w := by simp only [List.length_append, List.length_singleton] at hj; omega
      subst hjw
      have hget : (acc ++ [(x / 2, trunc128 ans)])[j]'hj = (x / 2, trunc128 ans) := by
        rw [List.getElem_append_right (by omega)]; simp [hacc_len]
      rw [hget]
      exact ⟨hAuxW, hNodeW⟩
  · intro j hj
    have hr := hrem j hj
    have hj_lt16 : i' + j < 16 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hmem_of_toNat _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), hr.1]
    · rw [hmem_of_toNat _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), hr.2.1]
    · have ht1 : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * (i' + j)) + 8#64).toNat = ADDR_OCT_NODES + 16 * (i' + j) + 8 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : Word).toNat = 8 by decide,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmem_of_toNat _ (by rw [ht1]; omega) (by rw [ht1]; omega) (by rw [ht1]; omega) (by rw [ht1]; omega), hr.2.2]
  · intro j hj
    have ha := hauth' j hj
    have ht0 : (authPtr' + BitVec.ofNat 64 (16 * j)).toNat = authPtr'.toNat + 16 * j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have ht1 : (authPtr' + BitVec.ofNat 64 (16 * j) + 8#64).toNat = authPtr'.toNat + 16 * j + 8 := by
      rw [BitVec.toNat_add, ht0, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by rw [hmem_of_toNat _ (by rw [ht0]; omega) (by rw [ht0]; omega) (by rw [ht0]; omega) (by rw [ht0]; omega), ha.1],
           by rw [hmem_of_toNat _ (by rw [ht1]; omega) (by rw [ht1]; omega) (by rw [ht1]; omega) (by rw [ht1]; omega), ha.2]⟩

/-- Inner level loop (`insns 9..72`, `base + 36#64 -> base + 292#64`): refines `octLevel pos l`. -/
private theorem exec_procOctMerge_level {image : Image} {base : Word}
    (hcode : CodeAt image base procOctMerge)
    (pos : BitVec 43) (l n remLvl : Nat) (s0 : MachineState)
    (hl : l + 1 < 2 ^ 16) (hn : n ≤ 16)
    (cont : List (Nat × Bytes 16) × List (Bytes 16) → OracleComp HashSpec (Exit × Nat))
    (maxRestCyc : Nat) :
    ∀ (k : Nat) (remNodes : List (Nat × Bytes 16)), remNodes.length ≤ k →
    ∀ (i w : Nat) (acc : List (Nat × Bytes 16)) (authPtr : Word) (auth : List (Bytes 16))
      (fuel : Nat) (s : MachineState),
      w ≤ i → i + remNodes.length = n → acc.length = w →
      (remNodes.map Prod.fst).Pairwise (· < ·) →
      (∀ p ∈ remNodes, p.1 < 2 ^ 17) →
      (octStep (remNodes.map Prod.fst)).2 ≤ auth.length →
      authPtr.toNat % 8 = 0 →
      authPtr.toNat + 16 * auth.length ≤ ADDR_HASH_IN →
      1 + 44 * (octStep (remNodes.map Prod.fst)).1.length ≤ fuel →
      s.pc = base + 36#64 →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg a3 = authPtr →
      s.getReg a4 = BitVec.ofNat 64 n →
      s.getReg a5 = BitVec.ofNat 64 remLvl →
      s.getReg a6 = BitVec.ofNat 64 (l + 1) →
      s.getReg a7 = BitVec.ofNat 64 i →
      s.getReg t1 = BitVec.ofNat 64 w →
      OctMergeFrame s0 s →
      s.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_CP_NODE 0#8 (pos48 pos) →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64 →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64 →
      OctBufAt s 0 acc →
      OctBufAt s i remNodes →
      AuthListAt s authPtr auth →
      (∀ (parents : List (Nat × Bytes 16)) (auth' : List (Bytes 16)) (authPtr' : Word)
         (s' : MachineState) (fuel' : Nat),
        fuel - (1 + 44 * (octStep (remNodes.map Prod.fst)).1.length) ≤ fuel' →
        parents.map Prod.fst = (octStep (remNodes.map Prod.fst)).1 →
        auth'.length + (octStep (remNodes.map Prod.fst)).2 = auth.length →
        authPtr'.toNat % 8 = 0 →
        authPtr'.toNat + 16 * auth'.length ≤ ADDR_HASH_IN →
        s'.pc = base + 292#64 →
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s'.getReg a3 = authPtr' →
        s'.getReg a5 = BitVec.ofNat 64 remLvl →
        s'.getReg a6 = BitVec.ofNat 64 (l + 1) →
        s'.getReg t1 = BitVec.ofNat 64 (w + parents.length) →
        OctMergeFrame s0 s' →
        s'.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_CP_NODE 0#8 (pos48 pos) →
        s'.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64 →
        s'.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64 →
        OctBufAt s' 0 (acc ++ parents) →
        AuthListAt s' authPtr' auth' →
        ExecMatches image fuel' s' (cont (acc ++ parents, auth')) maxRestCyc) →
      ExecMatches image fuel s
        (octLevel pos l remNodes auth >>= fun r =>
          (fun p => (p.1, (octStep (remNodes.map Prod.fst)).1.length + p.2)) <$> cont (acc ++ r.1, r.2))
        (1 + 173 * (octStep (remNodes.map Prod.fst)).1.length + maxRestCyc) := by
  intro k
  induction k with
  | zero =>
      intro remNodes hlen i w acc authPtr auth fuel s hwi hin haccL _ _ _ hal hptr hfuel
        hpc hgp ha3 ha4 ha5 ha6 ha7 ht1 hframe hw0 hz6 hz7 hacc hrem hauth hcont
      cases remNodes with
      | cons _ _ => simp at hlen
      | nil =>
          have hge : BitVec.ult (s.getReg a7) (s.getReg a4) = false := by
            rw [ha7, ha4]; exact bitvec_ult_ofNat_ge (by omega) (by omega) (by simp at hin; omega)
          have hse256 : signExtend13 256#13 = 256#64 := signExtend13_val (by omega)
          have st9 : Steps image s 1 1 (s.setPC (base + 292#64)) :=
            (step_bgeu_taken (codeAt_fetch_at hcode (i := 9) (by rfl) (decode_bgeu a7 a4 256#13 (by decide)) (by simpa using hpc)) hge).of_state_eq
              (by rw [hpc, hse256, add_word_const])
          have hspec : (octLevel pos l [] auth >>= fun r =>
              (fun p => (p.1, (octStep (([] : List (Nat × Bytes 16)).map Prod.fst)).1.length + p.2)) <$> cont (acc ++ r.1, r.2)) =
              cont (acc ++ [], auth) := by
            simp [octLevel, octStep]
          refine ((ExecMatches.of_steps (maxCyc := maxRestCyc) (by omega : 1 ≤ fuel) st9 ?_).of_spec_eq hspec.symm).mono_cycles
            (by simp [octStep])
          exact hcont [] auth authPtr (s.setPC (base + 292#64)) (fuel - 1)
            (by simp [octStep]) (by simp [octStep]) (by simp [octStep]) hal hptr rfl
            (by simpa using hgp) (by simpa using ha3) (by simpa using ha5) (by simpa using ha6)
            (by simpa using ht1) ⟨fun r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by rw [getReg_setPC]; exact hframe.1 r (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption),
              fun wa hout => by rw [getMem_setPC]; exact hframe.2 wa hout⟩
            hw0 hz6 hz7 (by simpa using hacc) hauth
  | succ k ih =>
      intro remNodes hlen i w acc authPtr auth fuel s hwi hin haccL hpw hlt hauthLen hal hptr hfuel
        hpc hgp ha3 ha4 ha5 ha6 ha7 ht1 hframe hw0 hz6 hz7 hacc hrem hauth hcont
      have hHI : ADDR_HASH_IN = 0x2000 := rfl
      have hHO : ADDR_HASH_OUT = 0x2180 := rfl
      have hON : ADDR_OCT_NODES = 0x2420 := rfl
      have hOA : ADDR_OCT_AUX = 0x2520 := rfl
      match remNodes with
      | [] =>
          exact ih [] (by simp) i w acc authPtr auth fuel s hwi hin haccL hpw hlt hauthLen hal hptr hfuel
            hpc hgp ha3 ha4 ha5 ha6 ha7 ht1 hframe hw0 hz6 hz7 hacc hrem hauth hcont
      | [(x, v)] =>
          have hx : x < 2 ^ 17 := hlt (x, v) (by simp)
          have hstep1 : octStep ([(x, v)].map Prod.fst) = ([x / 2], 1) := by simp only [List.map_cons, List.map_nil, octStep]
          have hauth_pos : 1 ≤ auth.length := by rw [hstep1] at hauthLen; exact hauthLen
          cases auth with
          | nil => simp at hauth_pos
          | cons a authRest =>
              have hrem0 : s.getMem (BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * i)) = BitVec.ofNat 64 x ∧ Words16At s (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i)) v := by have h := hrem 0 (by simp); simp only [Nat.add_zero] at h; exact h
              have ha0 : Words16At s authPtr a := by have h := hauth 0 (by simp); simp only [Nat.mul_zero, BitVec.add_zero] at h; exact h
              obtain ⟨s17, hPre, hpc17, ht2_17, ht3_17, ht4_17, hreg17, hmem17⟩ :=
                steps_octMerge_preamble hcode s i n x (by simp at hin; omega) hn hx hpc hgp ha4 ha7 hrem0.1
              have hptr16_toNat : (authPtr + 16#64).toNat = authPtr.toNat + 16 := by
                rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 by decide, Nat.mod_eq_of_lt (by simp at hptr; omega)]
              -- Common helper to finish the 1-element case after reaching base + 228#64
              have hfinish : ∀ (cD : Nat) (s57 : MachineState) (L R : Bytes 16),
                  cD ≤ 28 →
                  Steps image s cD cD s57 →
                  s57.pc = base + 228#64 →
                  s57.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
                  s57.getReg a3 = authPtr + 16#64 →
                  s57.getReg a4 = BitVec.ofNat 64 n →
                  s57.getReg a5 = BitVec.ofNat 64 remLvl →
                  s57.getReg a6 = BitVec.ofNat 64 (l + 1) →
                  s57.getReg a7 = BitVec.ofNat 64 (i + 1) →
                  s57.getReg t1 = BitVec.ofNat 64 w →
                  s57.getReg t2 = BitVec.ofNat 64 (x / 2) →
                  OctMergeFrame s0 s57 →
                  s57.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_CP_NODE 0#8 (pos48 pos) →
                  s57.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 (addr16 (l + 1)) (addr16 (x / 2)) 0#16 0#16 →
                  Words16At s57 (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) L →
                  Words16At s57 (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) R →
                  s57.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64 →
                  s57.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64 →
                  OctBufAt s57 0 acc →
                  AuthListAt s57 (authPtr + 16#64) authRest →
                  ExecMatches image fuel s
                    (hashCpNode pos (l + 1) (x / 2) L R >>= fun p =>
                      (fun r => (r.1, 1 + r.2)) <$> cont (acc ++ [(x / 2, p)], authRest))
                    (1 + 173 * 1 + maxRestCyc) := by
                intro cD s57 L R hcD hD hpc57 hgp57 ha3_57 ha4_57 ha5_57 ha6_57 ha7_57 ht1_57 ht2_57
                  hfr57 hw0_57 hw1_57 hL57 hR57 hz6_57 hz7_57 hacc57 hauth57
                refine (ExecMatches.of_steps (by rw [hstep1] at hfuel; simp at hfuel; omega : cD ≤ fuel) hD
                  (maxCyc := 145 + (1 + 173 * 0 + maxRestCyc)) ?_).mono_cycles (by omega)
                refine exec_octMerge_hash_and_store hcode pos (l + 1) x w (i + 1) n remLvl L R
                  acc [] (authPtr + 16#64) authRest s0 s57 (fuel - cD) (1 + 173 * 0 + maxRestCyc)
                  (by rw [hstep1] at hfuel; simp at hfuel; omega) (by omega) (by simp at hin ⊢; omega) hn haccL
                  (by rw [hptr16_toNat]; omega) (by rw [hptr16_toNat]; simp at hptr; omega)
                  hpc57 hgp57 ha3_57 ha4_57 ha5_57 ha6_57 ha7_57 ht1_57 ht2_57 hfr57
                  hw0_57 hw1_57 hL57 hR57 hz6_57 hz7_57 hacc57 (fun _ hj => by simp at hj) hauth57
                  (fun p => cont (acc ++ [(x / 2, p)], authRest)) ?_
                intro p sNext hpcN hgpN ha3N ha4N ha5N ha6N ha7N ht1N hfrN hw0N hz6N hz7N haccN hremN hauthN
                have hcall := ih [] (by simp) (i + 1) (w + 1) (acc ++ [(x / 2, p)]) (authPtr + 16#64) authRest
                  (fuel - cD - 16) sNext (by omega) (by simp at hin ⊢; omega)
                  (by simp [haccL]) (by simp) (by simp) (by simp [octStep])
                  (by rw [hptr16_toNat]; omega) (by rw [hptr16_toNat]; simp at hptr; omega)
                  (by rw [hstep1] at hfuel; simp [octStep] at hfuel ⊢; omega)
                  hpcN hgpN ha3N ha4N ha5N ha6N ha7N ht1N hfrN hw0N hz6N hz7N haccN hremN hauthN ?_
                · have hsp : (octLevel pos l [] authRest >>= fun r =>
                      (fun q => (q.1, (octStep (([] : List (Nat × Bytes 16)).map Prod.fst)).1.length + q.2)) <$>
                        cont ((acc ++ [(x / 2, p)]) ++ r.1, r.2)) = cont (acc ++ [(x / 2, p)], authRest) := by
                    simp [octLevel, octStep]
                  exact (hcall.of_spec_eq hsp).mono_cycles (by simp [octStep])
                · intro parents auth' authPtr' s' fuel' hf' hpf' hal' halP' hptrP'
                    hpc' hgp' ha3' ha5' ha6' ht1' hfr' hw0' hz6' hz7' hacc' hauth'
                  have hp_nil : parents = [] := by
                    have hlen0 : parents.length = 0 := by
                      have h1 := congrArg List.length hpf'
                      simp only [List.length_map, List.map_nil, octStep, List.length_nil] at h1
                      exact h1
                    exact List.eq_nil_of_length_eq_zero hlen0
                  subst hp_nil
                  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hacc' ht1' ⊢
                  exact hcont [(x / 2, p)] auth' authPtr' s' fuel'
                    (by rw [hstep1] at hfuel ⊢; simp [octStep] at hf' ⊢; omega)
                    (by rw [hstep1]; rfl)
                    (by rw [hstep1]; simp [octStep] at hal' ⊢; omega)
                    halP' hptrP' hpc' hgp' ha3' ha5' ha6' (by simpa using ht1') hfr' hw0' hz6' hz7' hacc' hauth'
              have hkeep_hash_mem : ∀ (sX : MachineState),
                  (∀ wa, wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) →
                         wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 16) → wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 24) →
                         wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) → wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) →
                         sX.getMem wa = s17.getMem wa) →
                  sX.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_CP_NODE 0#8 (pos48 pos) ∧
                  sX.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64 ∧
                  sX.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64 ∧
                  OctBufAt sX 0 acc ∧
                  AuthListAt sX (authPtr + 16#64) authRest ∧
                  (∀ wa : Word,
                    (wa.toNat < ADDR_HASH_IN ∨ (ADDR_HASH_IN + 64 ≤ wa.toNat ∧ wa.toNat < ADDR_HASH_OUT) ∨
                     (ADDR_HASH_OUT + 32 ≤ wa.toNat ∧ wa.toNat < ADDR_OCT_NODES) ∨ ADDR_OCT_AUX + 128 ≤ wa.toNat) →
                    sX.getMem wa = s0.getMem wa) := by
                intro sX hmX
                have hof_toNat : ∀ wa : Word, (wa.toNat < ADDR_HASH_IN + 8 ∨ ADDR_HASH_IN + 48 ≤ wa.toNat) →
                    sX.getMem wa = s.getMem wa := by
                  intro wa h
                  rw [hmX wa
                    (fun he => by subst he; revert h; decide)
                    (fun he => by subst he; revert h; decide)
                    (fun he => by subst he; revert h; decide)
                    (fun he => by subst he; revert h; decide)
                    (fun he => by subst he; revert h; decide), hmem17 wa]
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                · rw [hof_toNat _ (by decide), hw0]
                · rw [hof_toNat _ (by decide), hz6]
                · rw [hof_toNat _ (by decide), hz7]
                · intro j hj
                  have ha := hacc j hj; simp only [Nat.zero_add] at ha ⊢
                  have htN1 : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * j) + 8#64).toNat = ADDR_OCT_NODES + 16 * j + 8 := by
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : Word).toNat = 8 by decide,
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                  exact ⟨by rw [hof_toNat _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), ha.1],
                         by rw [hof_toNat _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), ha.2.1],
                         by rw [hof_toNat _ (by rw [htN1]; omega), ha.2.2]⟩
                · intro j hj
                  have hjj := hauth (j + 1) (by simp; omega)
                  have haddr : (authPtr + 16#64) + BitVec.ofNat 64 (16 * j) = authPtr + BitVec.ofNat 64 (16 * (j + 1)) := by
                    rw [add_word_const]; exact congrArg (authPtr + ·) (congrArg (BitVec.ofNat 64) (by omega))
                  have ht0 : ((authPtr + 16#64) + BitVec.ofNat 64 (16 * j)).toNat = authPtr.toNat + 16 * (j + 1) := by
                    rw [haddr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hptr; omega : 16 * (j + 1) < 2 ^ 64),
                      Nat.mod_eq_of_lt (by simp at hptr; omega)]
                  have ht1 : ((authPtr + 16#64) + BitVec.ofNat 64 (16 * j) + 8#64).toNat = authPtr.toNat + 16 * (j + 1) + 8 := by
                    rw [BitVec.toNat_add, ht0, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by simp at hptr; omega)]
                  exact ⟨by rw [hof_toNat _ (by rw [ht0]; simp at hptr; omega), haddr]; exact hjj.1,
                         by rw [hof_toNat _ (by rw [ht1]; simp at hptr; omega), haddr]; exact hjj.2⟩
                · intro wa hout; rw [hof_toNat wa (by omega), hframe.2 wa hout]
              by_cases hmod : x % 2 = 0
              · have hpc17' : s17.pc = base + 68#64 := by simpa [hmod] using hpc17
                obtain ⟨s19, hEvL, hpc19, hreg19, hmem19⟩ :=
                  steps_octMerge_evenLast hcode s17 i n (by simp at hin; omega) hn hpc17'
                    (by rw [hreg17 a4 (by decide) (by decide) (by decide) (by decide), ha4])
                    (by rw [hreg17 a7 (by decide) (by decide) (by decide) (by decide), ha7])
                obtain ⟨s57, hEA, hpc57, ht2_57, ha3_57, ha7_57, hreg57, hw8_57, hL57, hR57, hmem57⟩ :=
                  steps_octMerge_evenAuth hcode s19 i x (l + 1) v a authPtr (by simp at hin; omega) hx hl hal
                    (by simp at hptr; omega) hpc19
                    (by rw [hreg19 gp (by decide), hreg17 gp (by decide) (by decide) (by decide) (by decide), hgp])
                    (by rw [hreg19 a3 (by decide), hreg17 a3 (by decide) (by decide) (by decide) (by decide), ha3])
                    (by rw [hreg19 a6 (by decide), hreg17 a6 (by decide) (by decide) (by decide) (by decide), ha6])
                    (by rw [hreg19 a7 (by decide), hreg17 a7 (by decide) (by decide) (by decide) (by decide), ha7])
                    (by rw [hreg19 t2 (by decide), ht2_17])
                    (by rw [hreg19 t4 (by decide), ht4_17])
                    ⟨by rw [hmem19, hmem17, hrem0.2.1], by rw [hmem19, hmem17, hrem0.2.2]⟩
                    ⟨by rw [hmem19, hmem17, ha0.1], by rw [hmem19, hmem17, ha0.2]⟩
                have ⟨hw0_57, hz6_57, hz7_57, hacc57, hauth57, hfm57⟩ :=
                  hkeep_hash_mem s57 (fun wa h8 h16 h24 h32 h40 => by rw [hmem57 wa h8 h16 h24 h32 h40, hmem19 wa])
                have hspec :
                    (octLevel pos l [(x, v)] (a :: authRest) >>= fun r =>
                      (fun p => (p.1, (octStep ([(x, v)].map Prod.fst)).1.length + p.2)) <$> cont (acc ++ r.1, r.2)) =
                    (hashCpNode pos (l + 1) (x / 2) v a >>= fun p =>
                      (fun r => (r.1, 1 + r.2)) <$> cont (acc ++ [(x / 2, p)], authRest)) := by
                  simp [octLevel, hmod, octStep]
                refine ((hfinish 25 s57 v a (by omega)
                  (Steps.of_eq (Steps.trans hPre (Steps.trans hEvL hEA)) (by omega) (by omega))
                  hpc57
                  (by rw [hreg57 gp (by decide) (by decide) (by decide) (by decide) (by decide), hreg19 gp (by decide), hreg17 gp (by decide) (by decide) (by decide) (by decide), hgp])
                  ha3_57
                  (by rw [hreg57 a4 (by decide) (by decide) (by decide) (by decide) (by decide), hreg19 a4 (by decide), hreg17 a4 (by decide) (by decide) (by decide) (by decide), ha4])
                  (by rw [hreg57 a5 (by decide) (by decide) (by decide) (by decide) (by decide), hreg19 a5 (by decide), hreg17 a5 (by decide) (by decide) (by decide) (by decide), ha5])
                  (by rw [hreg57 a6 (by decide) (by decide) (by decide) (by decide) (by decide), hreg19 a6 (by decide), hreg17 a6 (by decide) (by decide) (by decide) (by decide), ha6])
                  ha7_57
                  (by rw [hreg57 t1 (by decide) (by decide) (by decide) (by decide) (by decide), hreg19 t1 (by decide), hreg17 t1 (by decide) (by decide) (by decide) (by decide), ht1])
                  ht2_57
                  ⟨fun r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6 => by
                    rw [hreg57 r ha3 ha7 ht2 ht5 ht6, hreg19 r ht5, hreg17 r ht2 ht3 ht4 ht5,
                      hframe.1 r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6], hfm57⟩
                  hw0_57 hw8_57 hL57 hR57 hz6_57 hz7_57 hacc57 hauth57).of_spec_eq hspec.symm).mono_cycles
                  (by rw [hstep1]; simp)
              · have hpc17' : s17.pc = base + 172#64 := by simpa [hmod] using hpc17
                obtain ⟨s57, hOAth, hpc57, ht2_57, ha3_57, ha7_57, hreg57, hw8_57, hL57, hR57, hmem57⟩ :=
                  steps_octMerge_oddAuth hcode s17 i x (l + 1) v a authPtr (by simp at hin; omega) hx hl hal
                    (by simp at hptr; omega) hpc17'
                    (by rw [hreg17 gp (by decide) (by decide) (by decide) (by decide), hgp])
                    (by rw [hreg17 a3 (by decide) (by decide) (by decide) (by decide), ha3])
                    (by rw [hreg17 a6 (by decide) (by decide) (by decide) (by decide), ha6])
                    (by rw [hreg17 a7 (by decide) (by decide) (by decide) (by decide), ha7])
                    ht2_17 ht4_17
                    ⟨by rw [hmem17, hrem0.2.1], by rw [hmem17, hrem0.2.2]⟩
                    ⟨by rw [hmem17, ha0.1], by rw [hmem17, ha0.2]⟩
                have ⟨hw0_57, hz6_57, hz7_57, hacc57, hauth57, hfm57⟩ := hkeep_hash_mem s57 hmem57
                have hspec :
                    (octLevel pos l [(x, v)] (a :: authRest) >>= fun r =>
                      (fun p => (p.1, (octStep ([(x, v)].map Prod.fst)).1.length + p.2)) <$> cont (acc ++ r.1, r.2)) =
                    (hashCpNode pos (l + 1) (x / 2) a v >>= fun p =>
                      (fun r => (r.1, 1 + r.2)) <$> cont (acc ++ [(x / 2, p)], authRest)) := by
                  simp [octLevel, hmod, octStep]
                refine ((hfinish 22 s57 a v (by omega)
                  (Steps.of_eq (Steps.trans hPre hOAth) (by omega) (by omega))
                  hpc57
                  (by rw [hreg57 gp (by decide) (by decide) (by decide) (by decide) (by decide), hreg17 gp (by decide) (by decide) (by decide) (by decide), hgp])
                  ha3_57
                  (by rw [hreg57 a4 (by decide) (by decide) (by decide) (by decide) (by decide), hreg17 a4 (by decide) (by decide) (by decide) (by decide), ha4])
                  (by rw [hreg57 a5 (by decide) (by decide) (by decide) (by decide) (by decide), hreg17 a5 (by decide) (by decide) (by decide) (by decide), ha5])
                  (by rw [hreg57 a6 (by decide) (by decide) (by decide) (by decide) (by decide), hreg17 a6 (by decide) (by decide) (by decide) (by decide), ha6])
                  ha7_57
                  (by rw [hreg57 t1 (by decide) (by decide) (by decide) (by decide) (by decide), hreg17 t1 (by decide) (by decide) (by decide) (by decide), ht1])
                  ht2_57
                  ⟨fun r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6 => by
                    rw [hreg57 r ha3 ha7 ht2 ht5 ht6, hreg17 r ht2 ht3 ht4 ht5,
                      hframe.1 r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6], hfm57⟩
                  hw0_57 hw8_57 hL57 hR57 hz6_57 hz7_57 hacc57 hauth57).of_spec_eq hspec.symm).mono_cycles
                  (by rw [hstep1]; simp)
      | (x, v) :: (y, u) :: rest =>
          have hx : x < 2 ^ 17 := hlt (x, v) (by simp)
          have hy : y < 2 ^ 17 := hlt (y, u) (by simp)
          have hxy : x < y := (List.pairwise_cons.mp hpw).1 y (by simp)
          have hpw_yr : (((y, u) :: rest).map Prod.fst).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
          have hpw_r : (rest.map Prod.fst).Pairwise (· < ·) := (List.pairwise_cons.mp hpw_yr).2
          have hrem0 : s.getMem (BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * i)) = BitVec.ofNat 64 x ∧ Words16At s (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * i)) v := by have h := hrem 0 (by simp); simp only [Nat.add_zero] at h; exact h
          have hrem1 : s.getMem (BitVec.ofNat 64 (ADDR_OCT_AUX + 8 * (i + 1))) = BitVec.ofNat 64 y ∧ Words16At s (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * (i + 1))) u := by exact hrem 1 (by simp)
          obtain ⟨s17, hPre, hpc17, ht2_17, ht3_17, ht4_17, hreg17, hmem17⟩ :=
            steps_octMerge_preamble hcode s i n x (by simp at hin; omega) hn hx hpc hgp ha4 ha7 hrem0.1
          -- Helper for preserving memory outside HASH_IN[8..48)
          have hkeep_gen : ∀ (sX : MachineState),
              (∀ wa, wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) →
                     wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 16) → wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 24) →
                     wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 32) → wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 40) →
                     sX.getMem wa = s17.getMem wa) →
              ∀ wa : Word, (wa.toNat < ADDR_HASH_IN + 8 ∨ ADDR_HASH_IN + 48 ≤ wa.toNat) →
                sX.getMem wa = s.getMem wa := by
            intro sX hmX wa h
            rw [hmX wa
              (fun he => by subst he; revert h; decide)
              (fun he => by subst he; revert h; decide)
              (fun he => by subst he; revert h; decide)
              (fun he => by subst he; revert h; decide)
              (fun he => by subst he; revert h; decide), hmem17 wa]
          by_cases hdiv : x / 2 = y / 2
          · -- Sibling merge: x % 2 = 0 ∧ y = x + 1
            have hmod : x % 2 = 0 := by omega
            have hyx : y = x + 1 := by omega
            have hstep_eq : octStep (((x, v) :: (y, u) :: rest).map Prod.fst) =
                ((x / 2) :: (octStep (rest.map Prod.fst)).1, (octStep (rest.map Prod.fst)).2) := by
              simp only [List.map_cons]; rw [octStep, if_pos hdiv]
            have hlen_step : (octStep (((x, v) :: (y, u) :: rest).map Prod.fst)).1.length =
                1 + (octStep (rest.map Prod.fst)).1.length := by rw [hstep_eq]; simp; omega
            have hpc17' : s17.pc = base + 68#64 := by simpa [hmod] using hpc17
            obtain ⟨s22, hEvP, hpc22, hreg22, hmem22⟩ :=
              steps_octMerge_evenPair hcode s17 i n x y (by simp at hin; omega) hn hx hy hmod hpc17'
                (by rw [hreg17 a4 (by decide) (by decide) (by decide) (by decide), ha4])
                (by rw [hreg17 a7 (by decide) (by decide) (by decide) (by decide), ha7])
                ht2_17 ht3_17 (by rw [hmem17, hrem1.1])
            have hpc22' : s22.pc = base + 88#64 := by simpa [hyx] using hpc22
            obtain ⟨s57, hSib, hpc57, ht2_57, ha7_57, hreg57, hw8_57, hL57, hR57, hmem57⟩ :=
              steps_octMerge_sib hcode s22 i x (l + 1) v u (by simp at hin; omega) hx hl hpc22'
                (by rw [hreg22 gp (by decide), hreg17 gp (by decide) (by decide) (by decide) (by decide), hgp])
                (by rw [hreg22 a6 (by decide), hreg17 a6 (by decide) (by decide) (by decide) (by decide), ha6])
                (by rw [hreg22 a7 (by decide), hreg17 a7 (by decide) (by decide) (by decide) (by decide), ha7])
                (by rw [hreg22 t2 (by decide), ht2_17])
                (by rw [hreg22 t4 (by decide), ht4_17])
                ⟨by rw [hmem22, hmem17, hrem0.2.1], by rw [hmem22, hmem17, hrem0.2.2]⟩
                ⟨by rw [hmem22, hmem17, hrem1.2.1], by rw [hmem22, hmem17, hrem1.2.2]⟩
            have hkp := hkeep_gen s57 (fun wa h8 h16 h24 h32 h40 => by rw [hmem57 wa h8 h16 h24 h32 h40, hmem22 wa])
            have hD : Steps image s 27 27 s57 :=
              Steps.of_eq (Steps.trans hPre (Steps.trans hEvP hSib)) (by omega) (by omega)
            have hspec :
                (octLevel pos l ((x, v) :: (y, u) :: rest) auth >>= fun r =>
                  (fun p => (p.1, (octStep (((x, v) :: (y, u) :: rest).map Prod.fst)).1.length + p.2)) <$>
                    cont (acc ++ r.1, r.2)) =
                (hashCpNode pos (l + 1) (x / 2) v u >>= fun p =>
                  (fun r => (r.1, 1 + r.2)) <$>
                    (octLevel pos l rest auth >>= fun r =>
                      (fun q => (q.1, (octStep (rest.map Prod.fst)).1.length + q.2)) <$>
                        cont ((acc ++ [(x / 2, p)]) ++ r.1, r.2))) := by
              rw [hlen_step, octLevel, if_pos hdiv]
              simp only [bind_assoc, map_bind, Functor.map_map, pure_bind, List.append_assoc, List.singleton_append]
              refine bind_congr fun p => bind_congr fun r => ?_
              congr 1; funext q; ext <;> [rfl; omega]
            refine ((ExecMatches.of_steps (by rw [hlen_step] at hfuel; omega : 27 ≤ fuel) hD
              (maxCyc := 145 + (1 + 173 * (octStep (rest.map Prod.fst)).1.length + maxRestCyc)) ?_).of_spec_eq hspec.symm).mono_cycles
              (by rw [hlen_step]; omega)
            refine exec_octMerge_hash_and_store hcode pos (l + 1) x w (i + 2) n remLvl v u
              acc rest authPtr auth s0 s57 (fuel - 27)
              (1 + 173 * (octStep (rest.map Prod.fst)).1.length + maxRestCyc)
              (by rw [hlen_step] at hfuel; omega) (by omega) (by simp at hin; omega) hn haccL hal hptr
              hpc57
              (by rw [hreg57 gp (by decide) (by decide) (by decide) (by decide), hreg22 gp (by decide), hreg17 gp (by decide) (by decide) (by decide) (by decide), hgp])
              (by rw [hreg57 a3 (by decide) (by decide) (by decide) (by decide), hreg22 a3 (by decide), hreg17 a3 (by decide) (by decide) (by decide) (by decide), ha3])
              (by rw [hreg57 a4 (by decide) (by decide) (by decide) (by decide), hreg22 a4 (by decide), hreg17 a4 (by decide) (by decide) (by decide) (by decide), ha4])
              (by rw [hreg57 a5 (by decide) (by decide) (by decide) (by decide), hreg22 a5 (by decide), hreg17 a5 (by decide) (by decide) (by decide) (by decide), ha5])
              (by rw [hreg57 a6 (by decide) (by decide) (by decide) (by decide), hreg22 a6 (by decide), hreg17 a6 (by decide) (by decide) (by decide) (by decide), ha6])
              ha7_57
              (by rw [hreg57 t1 (by decide) (by decide) (by decide) (by decide), hreg22 t1 (by decide), hreg17 t1 (by decide) (by decide) (by decide) (by decide), ht1])
              ht2_57
              ⟨fun r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6 => by
                rw [hreg57 r ha7 ht2 ht5 ht6, hreg22 r ht5, hreg17 r ht2 ht3 ht4 ht5,
                  hframe.1 r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6],
               fun wa hout => by rw [hkp wa (by omega), hframe.2 wa hout]⟩
              (by rw [hkp _ (by decide), hw0]) hw8_57 hL57 hR57
              (by rw [hkp _ (by decide), hz6]) (by rw [hkp _ (by decide), hz7])
              (by intro j hj; have ha := hacc j hj; simp only [Nat.zero_add] at ha ⊢
                  have htN1 : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * j) + 8#64).toNat = ADDR_OCT_NODES + 16 * j + 8 := by
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                  exact ⟨by rw [hkp _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), ha.1],
                         by rw [hkp _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), ha.2.1],
                         by rw [hkp _ (by rw [htN1]; omega), ha.2.2]⟩)
              (by intro j hj; have hr := hrem (j + 2) (by simp; omega)
                  have hidx : i + 2 + j = i + (j + 2) := by omega
                  have htN1 : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * (i + 2 + j)) + 8#64).toNat = ADDR_OCT_NODES + 16 * (i + 2 + j) + 8 := by
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by simp at hin; omega), Nat.mod_eq_of_lt (by simp at hin; omega)]
                  rw [hidx]
                  exact ⟨by rw [hkp _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hin; omega)]; omega)]; exact hr.1,
                         by rw [hkp _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hin; omega)]; omega)]; exact hr.2.1,
                         by rw [hkp _ (by rw [← hidx, htN1]; omega)]; exact hr.2.2⟩)
              (by intro j hj; have ha := hauth j hj
                  have ht0 : (authPtr + BitVec.ofNat 64 (16 * j)).toNat = authPtr.toNat + 16 * j := by
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
                  have ht1 : (authPtr + BitVec.ofNat 64 (16 * j) + 8#64).toNat = authPtr.toNat + 16 * j + 8 := by
                    rw [BitVec.toNat_add, ht0, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
                  exact ⟨by rw [hkp _ (by rw [ht0]; omega), ha.1], by rw [hkp _ (by rw [ht1]; omega), ha.2]⟩)
              (fun p => octLevel pos l rest auth >>= fun r =>
                (fun q => (q.1, (octStep (rest.map Prod.fst)).1.length + q.2)) <$>
                  cont ((acc ++ [(x / 2, p)]) ++ r.1, r.2)) ?_
            intro p sNext hpcN hgpN ha3N ha4N ha5N ha6N ha7N ht1N hfrN hw0N hz6N hz7N haccN hremN hauthN
            refine ih rest (by simp at hlen; omega) (i + 2) (w + 1) (acc ++ [(x / 2, p)]) authPtr auth
              (fuel - 27 - 16) sNext (by omega) (by simp at hin; omega) (by simp [haccL]) hpw_r
              (fun q hq => hlt q (by simp [hq])) (by rw [hstep_eq] at hauthLen; exact hauthLen) hal hptr
              (by rw [hlen_step] at hfuel; omega) hpcN hgpN ha3N ha4N ha5N ha6N ha7N ht1N hfrN
              hw0N hz6N hz7N haccN hremN hauthN ?_
            intro parents auth' authPtr' s' fuel' hf' hpf' hal' halP' hptrP'
              hpc' hgp' ha3' ha5' ha6' ht1' hfr' hw0' hz6' hz7' hacc' hauth'
            rw [List.append_assoc, List.singleton_append] at hacc' ⊢
            exact hcont ((x / 2, p) :: parents) auth' authPtr' s' fuel'
              (by rw [hlen_step]; omega)
              (by rw [hstep_eq]; simp [hpf'])
              (by rw [hstep_eq]; exact hal')
              halP' hptrP' hpc' hgp' ha3' ha5' ha6'
              (by simp only [List.length_cons]; rw [show w + (parents.length + 1) = w + 1 + parents.length by omega]; exact ht1')
              hfr' hw0' hz6' hz7' hacc' hauth'
          · -- Non-sibling: consumes 1 auth node, recurses on (y, u) :: rest
            have hstep_eq : octStep (((x, v) :: (y, u) :: rest).map Prod.fst) =
                ((x / 2) :: (octStep (((y, u) :: rest).map Prod.fst)).1,
                 (octStep (((y, u) :: rest).map Prod.fst)).2 + 1) := by
              simp only [List.map_cons]; rw [octStep, if_neg hdiv]
            have hlen_step : (octStep (((x, v) :: (y, u) :: rest).map Prod.fst)).1.length =
                1 + (octStep (((y, u) :: rest).map Prod.fst)).1.length := by rw [hstep_eq]; simp; omega
            have hauth_pos : 1 ≤ auth.length := by rw [hstep_eq] at hauthLen; dsimp at hauthLen; omega
            cases auth with
            | nil => simp at hauth_pos
            | cons a authRest =>
                have ha0 : Words16At s authPtr a := by have h := hauth 0 (by simp); simp only [Nat.mul_zero, BitVec.add_zero] at h; exact h
                have hptr16_toNat : (authPtr + 16#64).toNat = authPtr.toNat + 16 := by
                  rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 by decide, Nat.mod_eq_of_lt (by simp at hptr; omega)]
                have hfinish_ns : ∀ (cD : Nat) (s57 : MachineState) (L R : Bytes 16),
                    cD ≤ 28 →
                    Steps image s cD cD s57 →
                    s57.pc = base + 228#64 →
                    s57.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
                    s57.getReg a3 = authPtr + 16#64 →
                    s57.getReg a4 = BitVec.ofNat 64 n →
                    s57.getReg a5 = BitVec.ofNat 64 remLvl →
                    s57.getReg a6 = BitVec.ofNat 64 (l + 1) →
                    s57.getReg a7 = BitVec.ofNat 64 (i + 1) →
                    s57.getReg t1 = BitVec.ofNat 64 w →
                    s57.getReg t2 = BitVec.ofNat 64 (x / 2) →
                    OctMergeFrame s0 s57 →
                    (∀ wa : Word, (wa.toNat < ADDR_HASH_IN + 8 ∨ ADDR_HASH_IN + 48 ≤ wa.toNat) → s57.getMem wa = s.getMem wa) →
                    s57.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 (addr16 (l + 1)) (addr16 (x / 2)) 0#16 0#16 →
                    Words16At s57 (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) L →
                    Words16At s57 (BitVec.ofNat 64 (ADDR_HASH_IN + 32)) R →
                    ExecMatches image fuel s
                      (hashCpNode pos (l + 1) (x / 2) L R >>= fun p =>
                        (fun r => (r.1, 1 + r.2)) <$>
                          (octLevel pos l ((y, u) :: rest) authRest >>= fun r =>
                            (fun q => (q.1, (octStep (((y, u) :: rest).map Prod.fst)).1.length + q.2)) <$>
                              cont ((acc ++ [(x / 2, p)]) ++ r.1, r.2)))
                      (1 + 173 * (octStep (((x, v) :: (y, u) :: rest).map Prod.fst)).1.length + maxRestCyc) := by
                  intro cD s57 L R hcD hD hpc57 hgp57 ha3_57 ha4_57 ha5_57 ha6_57 ha7_57 ht1_57 ht2_57
                    hfr57 hkp hw8_57 hL57 hR57
                  refine (ExecMatches.of_steps (by rw [hlen_step] at hfuel; omega : cD ≤ fuel) hD
                    (maxCyc := 145 + (1 + 173 * (octStep (((y, u) :: rest).map Prod.fst)).1.length + maxRestCyc)) ?_).mono_cycles
                    (by rw [hlen_step]; omega)
                  refine exec_octMerge_hash_and_store hcode pos (l + 1) x w (i + 1) n remLvl L R
                    acc ((y, u) :: rest) (authPtr + 16#64) authRest s0 s57 (fuel - cD)
                    (1 + 173 * (octStep (((y, u) :: rest).map Prod.fst)).1.length + maxRestCyc)
                    (by rw [hlen_step] at hfuel; omega) (by omega) (by simp at hin ⊢; omega) hn haccL
                    (by rw [hptr16_toNat]; omega) (by rw [hptr16_toNat]; simp at hptr; omega)
                    hpc57 hgp57 ha3_57 ha4_57 ha5_57 ha6_57 ha7_57 ht1_57 ht2_57 hfr57
                    (by rw [hkp _ (by decide), hw0]) hw8_57 hL57 hR57
                    (by rw [hkp _ (by decide), hz6]) (by rw [hkp _ (by decide), hz7])
                    (by intro j hj; have ha := hacc j hj; simp only [Nat.zero_add] at ha ⊢
                        have htN1 : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * j) + 8#64).toNat = ADDR_OCT_NODES + 16 * j + 8 := by
                          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        exact ⟨by rw [hkp _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), ha.1],
                               by rw [hkp _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), ha.2.1],
                               by rw [hkp _ (by rw [htN1]; omega), ha.2.2]⟩)
                    (by intro j hj; have hr := hrem (j + 1) (by simp at hj ⊢; omega)
                        have hidx : i + 1 + j = i + (j + 1) := by omega
                        have htN1 : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * (i + 1 + j)) + 8#64).toNat = ADDR_OCT_NODES + 16 * (i + 1 + j) + 8 := by
                          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by simp at hin hj; omega), Nat.mod_eq_of_lt (by simp at hin hj; omega)]
                        rw [hidx]
                        exact ⟨by rw [hkp _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hin hj; omega)]; omega)]; exact hr.1,
                               by rw [hkp _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hin hj; omega)]; omega)]; exact hr.2.1,
                               by rw [hkp _ (by rw [← hidx, htN1]; omega)]; exact hr.2.2⟩)
                    (by intro j hj; have hjj := hauth (j + 1) (by simp; omega)
                        have haddr : (authPtr + 16#64) + BitVec.ofNat 64 (16 * j) = authPtr + BitVec.ofNat 64 (16 * (j + 1)) := by
                          rw [add_word_const]; exact congrArg (authPtr + ·) (congrArg (BitVec.ofNat 64) (by omega))
                        have ht0 : ((authPtr + 16#64) + BitVec.ofNat 64 (16 * j)).toNat = authPtr.toNat + 16 * (j + 1) := by
                          rw [haddr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hptr; omega : 16 * (j + 1) < 2 ^ 64), Nat.mod_eq_of_lt (by simp at hptr; omega)]
                        have ht1 : ((authPtr + 16#64) + BitVec.ofNat 64 (16 * j) + 8#64).toNat = authPtr.toNat + 16 * (j + 1) + 8 := by
                          rw [BitVec.toNat_add, ht0, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by simp at hptr; omega)]
                        exact ⟨by rw [hkp _ (by rw [ht0]; simp at hptr; omega), haddr]; exact hjj.1,
                               by rw [hkp _ (by rw [ht1]; simp at hptr; omega), haddr]; exact hjj.2⟩)
                    (fun p => octLevel pos l ((y, u) :: rest) authRest >>= fun r =>
                      (fun q => (q.1, (octStep (((y, u) :: rest).map Prod.fst)).1.length + q.2)) <$>
                        cont ((acc ++ [(x / 2, p)]) ++ r.1, r.2)) ?_
                  intro p sNext hpcN hgpN ha3N ha4N ha5N ha6N ha7N ht1N hfrN hw0N hz6N hz7N haccN hremN hauthN
                  refine ih ((y, u) :: rest) (by simp at hlen ⊢; omega) (i + 1) (w + 1) (acc ++ [(x / 2, p)])
                    (authPtr + 16#64) authRest (fuel - cD - 16) sNext (by omega) (by simp at hin ⊢; omega)
                    (by simp [haccL]) hpw_yr (fun q hq => hlt q (by simp [hq]))
                    (by rw [hstep_eq] at hauthLen; dsimp at hauthLen; omega)
                    (by rw [hptr16_toNat]; omega) (by rw [hptr16_toNat]; simp at hptr; omega)
                    (by rw [hlen_step] at hfuel; omega) hpcN hgpN ha3N ha4N ha5N ha6N ha7N ht1N hfrN
                    hw0N hz6N hz7N haccN hremN hauthN ?_
                  intro parents auth' authPtr' s' fuel' hf' hpf' hal' halP' hptrP'
                    hpc' hgp' ha3' ha5' ha6' ht1' hfr' hw0' hz6' hz7' hacc' hauth'
                  rw [List.append_assoc, List.singleton_append] at hacc' ⊢
                  exact hcont ((x / 2, p) :: parents) auth' authPtr' s' fuel'
                    (by rw [hlen_step]; omega)
                    (by rw [hstep_eq]; simp [hpf'])
                    (by rw [hstep_eq]; simp at hal' ⊢; omega)
                    halP' hptrP' hpc' hgp' ha3' ha5' ha6'
                    (by simp only [List.length_cons]; rw [show w + (parents.length + 1) = w + 1 + parents.length by omega]; exact ht1')
                    hfr' hw0' hz6' hz7' hacc' hauth'
                by_cases hmod : x % 2 = 0
                · have hyx_ne : y ≠ x + 1 := by omega
                  have hpc17' : s17.pc = base + 68#64 := by simpa [hmod] using hpc17
                  obtain ⟨s22, hEvP, hpc22, hreg22, hmem22⟩ :=
                    steps_octMerge_evenPair hcode s17 i n x y (by simp at hin; omega) hn hx hy hmod hpc17'
                      (by rw [hreg17 a4 (by decide) (by decide) (by decide) (by decide), ha4])
                      (by rw [hreg17 a7 (by decide) (by decide) (by decide) (by decide), ha7])
                      ht2_17 ht3_17 (by rw [hmem17, hrem1.1])
                  have hpc22' : s22.pc = base + 128#64 := by simpa [hyx_ne] using hpc22
                  obtain ⟨s57, hEA, hpc57, ht2_57, ha3_57, ha7_57, hreg57, hw8_57, hL57, hR57, hmem57⟩ :=
                    steps_octMerge_evenAuth hcode s22 i x (l + 1) v a authPtr (by simp at hin; omega) hx hl hal
                      (by simp at hptr; omega) hpc22'
                      (by rw [hreg22 gp (by decide), hreg17 gp (by decide) (by decide) (by decide) (by decide), hgp])
                      (by rw [hreg22 a3 (by decide), hreg17 a3 (by decide) (by decide) (by decide) (by decide), ha3])
                      (by rw [hreg22 a6 (by decide), hreg17 a6 (by decide) (by decide) (by decide) (by decide), ha6])
                      (by rw [hreg22 a7 (by decide), hreg17 a7 (by decide) (by decide) (by decide) (by decide), ha7])
                      (by rw [hreg22 t2 (by decide), ht2_17])
                      (by rw [hreg22 t4 (by decide), ht4_17])
                      ⟨by rw [hmem22, hmem17, hrem0.2.1], by rw [hmem22, hmem17, hrem0.2.2]⟩
                      ⟨by rw [hmem22, hmem17, ha0.1], by rw [hmem22, hmem17, ha0.2]⟩
                  have hkp := hkeep_gen s57 (fun wa h8 h16 h24 h32 h40 => by rw [hmem57 wa h8 h16 h24 h32 h40, hmem22 wa])
                  have hspec :
                      (octLevel pos l ((x, v) :: (y, u) :: rest) (a :: authRest) >>= fun r =>
                        (fun p => (p.1, (octStep (((x, v) :: (y, u) :: rest).map Prod.fst)).1.length + p.2)) <$>
                          cont (acc ++ r.1, r.2)) =
                      (hashCpNode pos (l + 1) (x / 2) v a >>= fun p =>
                        (fun r => (r.1, 1 + r.2)) <$>
                          (octLevel pos l ((y, u) :: rest) authRest >>= fun r =>
                            (fun q => (q.1, (octStep (((y, u) :: rest).map Prod.fst)).1.length + q.2)) <$>
                              cont ((acc ++ [(x / 2, p)]) ++ r.1, r.2))) := by
                    rw [hlen_step, octLevel, if_neg hdiv, if_pos hmod]
                    simp only [List.headD_cons, List.tail_cons, bind_assoc, map_bind, Functor.map_map, pure_bind, List.append_assoc, List.singleton_append]
                    refine bind_congr fun p => bind_congr fun r => ?_
                    congr 1; funext q; ext <;> [rfl; omega]
                  exact (hfinish_ns 28 s57 v a (by omega)
                    (Steps.of_eq (Steps.trans hPre (Steps.trans hEvP hEA)) (by omega) (by omega))
                    hpc57
                    (by rw [hreg57 gp (by decide) (by decide) (by decide) (by decide) (by decide), hreg22 gp (by decide), hreg17 gp (by decide) (by decide) (by decide) (by decide), hgp])
                    ha3_57
                    (by rw [hreg57 a4 (by decide) (by decide) (by decide) (by decide) (by decide), hreg22 a4 (by decide), hreg17 a4 (by decide) (by decide) (by decide) (by decide), ha4])
                    (by rw [hreg57 a5 (by decide) (by decide) (by decide) (by decide) (by decide), hreg22 a5 (by decide), hreg17 a5 (by decide) (by decide) (by decide) (by decide), ha5])
                    (by rw [hreg57 a6 (by decide) (by decide) (by decide) (by decide) (by decide), hreg22 a6 (by decide), hreg17 a6 (by decide) (by decide) (by decide) (by decide), ha6])
                    ha7_57
                    (by rw [hreg57 t1 (by decide) (by decide) (by decide) (by decide) (by decide), hreg22 t1 (by decide), hreg17 t1 (by decide) (by decide) (by decide) (by decide), ht1])
                    ht2_57
                    ⟨fun r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6 => by
                      rw [hreg57 r ha3 ha7 ht2 ht5 ht6, hreg22 r ht5, hreg17 r ht2 ht3 ht4 ht5,
                        hframe.1 r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6],
                     fun wa hout => by rw [hkp wa (by omega), hframe.2 wa hout]⟩
                    hkp hw8_57 hL57 hR57).of_spec_eq hspec.symm
                · have hpc17' : s17.pc = base + 172#64 := by simpa [hmod] using hpc17
                  obtain ⟨s57, hOAth, hpc57, ht2_57, ha3_57, ha7_57, hreg57, hw8_57, hL57, hR57, hmem57⟩ :=
                    steps_octMerge_oddAuth hcode s17 i x (l + 1) v a authPtr (by simp at hin; omega) hx hl hal
                      (by simp at hptr; omega) hpc17'
                      (by rw [hreg17 gp (by decide) (by decide) (by decide) (by decide), hgp])
                      (by rw [hreg17 a3 (by decide) (by decide) (by decide) (by decide), ha3])
                      (by rw [hreg17 a6 (by decide) (by decide) (by decide) (by decide), ha6])
                      (by rw [hreg17 a7 (by decide) (by decide) (by decide) (by decide), ha7])
                      ht2_17 ht4_17
                      ⟨by rw [hmem17, hrem0.2.1], by rw [hmem17, hrem0.2.2]⟩
                      ⟨by rw [hmem17, ha0.1], by rw [hmem17, ha0.2]⟩
                  have hkp := hkeep_gen s57 hmem57
                  have hspec :
                      (octLevel pos l ((x, v) :: (y, u) :: rest) (a :: authRest) >>= fun r =>
                        (fun p => (p.1, (octStep (((x, v) :: (y, u) :: rest).map Prod.fst)).1.length + p.2)) <$>
                          cont (acc ++ r.1, r.2)) =
                      (hashCpNode pos (l + 1) (x / 2) a v >>= fun p =>
                        (fun r => (r.1, 1 + r.2)) <$>
                          (octLevel pos l ((y, u) :: rest) authRest >>= fun r =>
                            (fun q => (q.1, (octStep (((y, u) :: rest).map Prod.fst)).1.length + q.2)) <$>
                              cont ((acc ++ [(x / 2, p)]) ++ r.1, r.2))) := by
                    rw [hlen_step, octLevel, if_neg hdiv, if_neg hmod]
                    simp only [List.headD_cons, List.tail_cons, bind_assoc, map_bind, Functor.map_map, pure_bind, List.append_assoc, List.singleton_append]
                    refine bind_congr fun p => bind_congr fun r => ?_
                    congr 1; funext q; ext <;> [rfl; omega]
                  exact (hfinish_ns 22 s57 a v (by omega)
                    (Steps.of_eq (Steps.trans hPre hOAth) (by omega) (by omega))
                    hpc57
                    (by rw [hreg57 gp (by decide) (by decide) (by decide) (by decide) (by decide), hreg17 gp (by decide) (by decide) (by decide) (by decide), hgp])
                    ha3_57
                    (by rw [hreg57 a4 (by decide) (by decide) (by decide) (by decide) (by decide), hreg17 a4 (by decide) (by decide) (by decide) (by decide), ha4])
                    (by rw [hreg57 a5 (by decide) (by decide) (by decide) (by decide) (by decide), hreg17 a5 (by decide) (by decide) (by decide) (by decide), ha5])
                    (by rw [hreg57 a6 (by decide) (by decide) (by decide) (by decide) (by decide), hreg17 a6 (by decide) (by decide) (by decide) (by decide), ha6])
                    ha7_57
                    (by rw [hreg57 t1 (by decide) (by decide) (by decide) (by decide) (by decide), hreg17 t1 (by decide) (by decide) (by decide) (by decide), ht1])
                    ht2_57
                    ⟨fun r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6 => by
                      rw [hreg57 r ha3 ha7 ht2 ht5 ht6, hreg17 r ht2 ht3 ht4 ht5,
                        hframe.1 r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6],
                     fun wa hout => by rw [hkp wa (by omega), hframe.2 wa hout]⟩
                    hkp hw8_57 hL57 hR57).of_spec_eq hspec.symm

/-- Outer level loop (`insns 6..77`, `base + 24#64 -> ret`): refines `octClimb pos remLvl l`. -/
private theorem octStep_pos_of_pos : ∀ l : List Nat, 0 < l.length → 0 < (octStep l).1.length
  | [], h => by simp at h
  | [x], _ => by simp [octStep]
  | x :: y :: rest, _ => by rw [octStep]; split_ifs <;> simp

private theorem exec_procOctMerge_outer {image : Image} {base : Word}
    (hcode : CodeAt image base procOctMerge)
    (pos : BitVec 43) (s0 : MachineState) (hra : (s0.getReg ra).toNat % 2 = 0)
    (cont : List (Nat × Bytes 16) × List (Bytes 16) → OracleComp HashSpec (Exit × Nat))
    (maxRestCyc : Nat) :
    ∀ (remLvl l : Nat) (nodes : List (Nat × Bytes 16)) (authPtr : Word) (auth : List (Bytes 16))
      (fuel : Nat) (s : MachineState),
      l + remLvl < 2 ^ 16 →
      nodes.length ≤ 16 →
      (nodes.map Prod.fst).Pairwise (· < ·) →
      (∀ p ∈ nodes, p.1 < 2 ^ 17) →
      octSizeAux remLvl (nodes.map Prod.fst) ≤ auth.length →
      authPtr.toNat % 8 = 0 →
      authPtr.toNat + 16 * auth.length ≤ ADDR_HASH_IN →
      2 + 8 * remLvl + 44 * octNodesAux remLvl (nodes.map Prod.fst) ≤ fuel →
      s.pc = base + 24#64 →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg a3 = authPtr →
      s.getReg a4 = BitVec.ofNat 64 nodes.length →
      s.getReg a5 = BitVec.ofNat 64 remLvl →
      s.getReg a6 = BitVec.ofNat 64 (l + 1) →
      OctMergeFrame s0 s →
      s.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_CP_NODE 0#8 (pos48 pos) →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) = 0#64 →
      s.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) = 0#64 →
      OctBufAt s 0 nodes →
      AuthListAt s authPtr auth →
      (∀ (top : List (Nat × Bytes 16)) (auth' : List (Bytes 16)) (s' : MachineState) (fuel' : Nat),
        fuel - (2 + 8 * remLvl + 44 * octNodesAux remLvl (nodes.map Prod.fst)) ≤ fuel' →
        (0 < nodes.length → 0 < top.length) →
        PostOctMerge s0 s' top →
        ExecMatches image fuel' s' (cont (top, auth')) maxRestCyc) →
      ExecMatches image fuel s
        (octClimb pos remLvl l nodes auth >>= fun r =>
          (fun p => (p.1, octNodesAux remLvl (nodes.map Prod.fst) + p.2)) <$> cont r)
        (2 + 8 * remLvl + 173 * octNodesAux remLvl (nodes.map Prod.fst) + maxRestCyc) := by
  intro remLvl
  induction remLvl with
  | zero =>
      intro l nodes authPtr auth fuel s _ _ _ _ _ _ _ hfuel hpc hgp _ _ ha5 _ hframe _ _ _ hbuf _ hcont
      have hse284 : signExtend13 284#13 = 284#64 := signExtend13_val (by omega)
      have st6 : Steps image s 1 1 (s.setPC (base + 308#64)) :=
        (step_beq_taken (codeAt_fetch_at hcode (i := 6) (by rfl) (decode_beq a5 zero 284#13 (by decide)) (by simpa using hpc))
          (by rw [ha5, getReg_zero])).of_state_eq (by rw [hpc, hse284, add_word_const])
      have hs_ra : s.getReg ra = s0.getReg ra :=
        hframe.1 ra (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have st77 : Steps image (s.setPC (base + 308#64)) 1 1 (s.setPC (s0.getReg ra)) :=
        (step_jalr (codeAt_fetch_at hcode (i := 77) (by rfl) (decode_jalr ..) rfl)).of_state_eq
          (by rw [setReg_zero, getReg_setPC, hs_ra, mask_even_word _ hra, setPC_setPC])
      have h2 : Steps image s 2 2 (s.setPC (s0.getReg ra)) := Steps.trans st6 st77
      have hspec : (octClimb pos 0 l nodes auth >>= fun r =>
          (fun p => (p.1, octNodesAux 0 (nodes.map Prod.fst) + p.2)) <$> cont r) = cont (nodes, auth) := by
        simp [octClimb, octNodesAux]
      have hpost : PostOctMerge s0 (s.setPC (s0.getReg ra)) nodes :=
        ⟨rfl, fun r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6 => by
          rw [getReg_setPC]; exact hframe.1 r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6,
         by simpa using hbuf, fun wa hout => by rw [getMem_setPC]; exact hframe.2 wa hout⟩
      exact ((ExecMatches.of_steps (by simp [octNodesAux] at hfuel; omega : 2 ≤ fuel) h2
        (hcont nodes auth _ (fuel - 2) (by simp [octNodesAux]) id hpost)).of_spec_eq hspec.symm).mono_cycles
        (by simp [octNodesAux])
  | succ r ih =>
      intro l nodes authPtr auth fuel s hl hn hpw hlt hsz hal hptr hfuel hpc hgp ha3 ha4 ha5 ha6
        hframe hw0 hz6 hz7 hbuf hauth hcont
      have hne0 : s.getReg a5 ≠ s.getReg zero := by
        rw [ha5, getReg_zero]; intro heq; have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r + 1 < 2 ^ 64)] at ht; omega
      have st6 : Steps image s 1 1 (s.setPC (base + 28#64)) :=
        (step_beq_not_taken (codeAt_fetch_at hcode (i := 6) (by rfl) (decode_beq a5 zero 284#13 (by decide)) (by simpa using hpc)) hne0).of_state_eq
          (by rw [hpc, add_word_const])
      let p8 := s.setReg a7 0#64
      have st7 : Steps image (s.setPC (base + 28#64)) 1 1 (p8.setPC (base + 32#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 7) (by rfl) (decode_addi a7 zero 0#12) rfl)).of_state_eq
          (by dsimp only [p8]; rw [getReg_zero, signExtend12_zero, BitVec.add_zero, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let s9 := (p8.setReg t1 0#64).setPC (base + 36#64)
      have st8 : Steps image (p8.setPC (base + 32#64)) 1 1 s9 :=
        (step_addi (codeAt_fetch_at hcode (i := 8) (by rfl) (decode_addi t1 zero 0#12) rfl)).of_state_eq
          (by dsimp only [s9]; rw [getReg_zero, signExtend12_zero, BitVec.add_zero, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have hpre3 : Steps image s 3 3 s9 := Steps.of_eq (Steps.trans st6 (Steps.trans st7 st8)) (by omega) (by omega)
      have hsz' : (octStep (nodes.map Prod.fst)).2 + octSizeAux r (octStep (nodes.map Prod.fst)).1 ≤ auth.length := by
        simpa [octSizeAux] using hsz
      have hnodes_eq : octNodesAux (r + 1) (nodes.map Prod.fst) =
          (octStep (nodes.map Prod.fst)).1.length + octNodesAux r (octStep (nodes.map Prod.fst)).1 := rfl
      have hspec :
          (octClimb pos (r + 1) l nodes auth >>= fun res =>
            (fun p => (p.1, octNodesAux (r + 1) (nodes.map Prod.fst) + p.2)) <$> cont res) =
          (octLevel pos l nodes auth >>= fun res =>
            (fun p => (p.1, (octStep (nodes.map Prod.fst)).1.length + p.2)) <$>
              (octClimb pos r (l + 1) ([] ++ res.1) res.2 >>= fun res2 =>
                (fun q => (q.1, octNodesAux r (octStep (nodes.map Prod.fst)).1 + q.2)) <$> cont res2)) := by
        rw [hnodes_eq, octClimb]
        simp only [List.nil_append, bind_assoc, map_bind, Functor.map_map]
        refine bind_congr fun res => bind_congr fun res2 => ?_
        congr 1; funext q; ext <;> [rfl; omega]
      refine ((ExecMatches.of_steps (by rw [hnodes_eq] at hfuel; omega : 3 ≤ fuel) hpre3
        (maxCyc := 1 + 173 * (octStep (nodes.map Prod.fst)).1.length +
          (4 + (2 + 8 * r + 173 * octNodesAux r (octStep (nodes.map Prod.fst)).1 + maxRestCyc)))
        ?_).of_spec_eq hspec.symm).mono_cycles (by rw [hnodes_eq]; omega)
      refine exec_procOctMerge_level hcode pos l nodes.length (r + 1) s0 (by omega) hn
        (fun res => octClimb pos r (l + 1) res.1 res.2 >>= fun res2 =>
          (fun q => (q.1, octNodesAux r (octStep (nodes.map Prod.fst)).1 + q.2)) <$> cont res2)
        (4 + (2 + 8 * r + 173 * octNodesAux r (octStep (nodes.map Prod.fst)).1 + maxRestCyc))
        nodes.length nodes (Nat.le_refl _) 0 0 [] authPtr auth (fuel - 3) s9
        (by omega) (by omega) rfl hpw hlt (by omega) hal hptr (by rw [hnodes_eq] at hfuel; omega) rfl
        (by dsimp only [s9, p8]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hgp])
        (by dsimp only [s9, p8]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ha3])
        (by dsimp only [s9, p8]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ha4])
        (by dsimp only [s9, p8]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ha5])
        (by dsimp only [s9, p8]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ha6])
        (by dsimp only [s9, p8]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)])
        (by dsimp only [s9]; rw [getReg_setPC, getReg_setReg_eq (by decide)])
        ⟨fun r' ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6 => by
          dsimp only [s9, p8]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ ht1.symm, getReg_setReg_ne _ _ _ _ ha7.symm]
          exact hframe.1 r' ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6,
         fun wa hout => by dsimp only [s9, p8]; rw [getMem_setPC, getMem_setReg, getMem_setReg]; exact hframe.2 wa hout⟩
        (by dsimp only [s9, p8]; rw [getMem_setPC, getMem_setReg, getMem_setReg, hw0])
        (by dsimp only [s9, p8]; rw [getMem_setPC, getMem_setReg, getMem_setReg, hz6])
        (by dsimp only [s9, p8]; rw [getMem_setPC, getMem_setReg, getMem_setReg, hz7])
        (fun _ hj => by simp at hj)
        (by dsimp only [s9, p8]; simpa using hbuf)
        (by dsimp only [s9, p8]; simpa using hauth) ?_
      intro parents auth' authPtr' s73 fuel' hf' hpf' hal' halP' hptrP'
        hpc73 hgp73 ha3_73 ha5_73 ha6_73 ht1_73 hfr73 hw0_73 hz6_73 hz7_73 hbuf73 hauth73
      simp only [List.nil_append, Nat.zero_add] at hbuf73 ht1_73 ⊢
      -- Insns 73..76: mv a4 t1; addi a6 a6 1; addi a5 a5 -1; j -280 (-> +24)
      let q1 := s73.setReg a4 (BitVec.ofNat 64 parents.length)
      have st73 : Steps image s73 1 1 (q1.setPC (base + 296#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 73) (by rfl) (decode_addi a4 t1 0#12) (by simpa using hpc73))).of_state_eq
          (by dsimp only [q1]; rw [ht1_73, signExtend12_zero, BitVec.add_zero, hpc73, add_word_const])
      have ha6_q1 : q1.getReg a6 + signExtend12 1#12 = BitVec.ofNat 64 (l + 1 + 1) := by
        dsimp only [q1]; rw [getReg_setReg_ne _ _ _ _ (by decide), ha6_73, signExtend12_one, ← BitVec.ofNat_add]
      let q2 := q1.setReg a6 (BitVec.ofNat 64 (l + 1 + 1))
      have st74 : Steps image (q1.setPC (base + 296#64)) 1 1 (q2.setPC (base + 300#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 74) (by rfl) (decode_addi a6 a6 1#12) rfl)).of_state_eq
          (by dsimp only [q2]; rw [getReg_setPC, ha6_q1, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      have ha5_q2 : q2.getReg a5 + signExtend12 0xFFF#12 = BitVec.ofNat 64 r := by
        dsimp only [q2, q1]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          ha5_73, signExtend12_neg1]; exact word_pred_ofNat (by omega)
      let q3 := q2.setReg a5 (BitVec.ofNat 64 r)
      have st75 : Steps image (q2.setPC (base + 300#64)) 1 1 (q3.setPC (base + 304#64)) :=
        (step_addi (codeAt_fetch_at hcode (i := 75) (by rfl) (decode_addi a5 a5 0xFFF#12) rfl)).of_state_eq
          (by dsimp only [q3]; rw [getReg_setPC, ha5_q2, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
      let sNext := q3.setPC (base + 24#64)
      have st76 : Steps image (q3.setPC (base + 304#64)) 1 1 sNext :=
        (step_jal (codeAt_fetch_at hcode (i := 76) (by rfl) (decode_jal zero 0x1FFEE8#21 (by decide)) rfl)).of_state_eq
          (by dsimp only [sNext]; rw [setReg_zero, pc_setPC', se21_neg280, add_word_sub base 304 280 (by omega), setPC_setPC])
      have hend4 : Steps image s73 4 4 sNext :=
        Steps.of_eq (Steps.trans st73 (Steps.trans st74 (Steps.trans st75 st76))) (by omega) (by omega)
      have hplen : parents.length ≤ 16 := by
        have h1 : parents.length = (octStep (nodes.map Prod.fst)).1.length := by
          have := congrArg List.length hpf'; simpa using this
        have h2 := octStep_length_le (nodes.map Prod.fst)
        simp only [List.length_map] at h2; omega
      have hppw : (parents.map Prod.fst).Pairwise (· < ·) := by
        rw [hpf']; exact octStep_pairwise _ hpw
      have hplt : ∀ p ∈ parents, p.1 < 2 ^ 17 := by
        intro p hp
        have hmem : p.1 ∈ (octStep (nodes.map Prod.fst)).1 := by rw [← hpf']; exact List.mem_map_of_mem hp
        have hlt2 := octStep_mem_lt (nodes.map Prod.fst) (2 ^ 16) (by
          intro u hu; rcases List.mem_map.mp hu with ⟨q, hq, rfl⟩; have := hlt q hq; omega) p.1 hmem
        omega
      refine ExecMatches.of_steps (by rw [hnodes_eq] at hfuel; omega : 4 ≤ fuel') hend4 ?_
      have hcall := ih (l + 1) parents authPtr' auth' (fuel' - 4) sNext
        (by omega) hplen hppw hplt (by rw [hpf']; omega) halP' hptrP'
        (by rw [hpf']; rw [hnodes_eq] at hfuel; omega) rfl
        (by dsimp only [sNext, q3, q2, q1]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), hgp73])
        (by dsimp only [sNext, q3, q2, q1]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), ha3_73])
        (by dsimp only [sNext, q3, q2, q1]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)])
        (by dsimp only [sNext, q3]; rw [getReg_setPC, getReg_setReg_eq (by decide)])
        (by dsimp only [sNext, q3, q2]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)])
        ⟨fun r' ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6 => by
          dsimp only [sNext, q3, q2, q1]
          rw [getReg_setPC, getReg_setReg_ne _ _ _ _ ha5.symm, getReg_setReg_ne _ _ _ _ ha6.symm, getReg_setReg_ne _ _ _ _ ha4.symm]
          exact hfr73.1 r' ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ht0 ht1 ht2 ht3 ht4 ht5 ht6,
         fun wa hout => by dsimp only [sNext, q3, q2, q1]; rw [getMem_setPC, getMem_setReg, getMem_setReg, getMem_setReg]; exact hfr73.2 wa hout⟩
        (by dsimp only [sNext, q3, q2, q1]; rw [getMem_setPC, getMem_setReg, getMem_setReg, getMem_setReg, hw0_73])
        (by dsimp only [sNext, q3, q2, q1]; rw [getMem_setPC, getMem_setReg, getMem_setReg, getMem_setReg, hz6_73])
        (by dsimp only [sNext, q3, q2, q1]; rw [getMem_setPC, getMem_setReg, getMem_setReg, getMem_setReg, hz7_73])
        (by dsimp only [sNext, q3, q2, q1]; simpa using hbuf73)
        (by dsimp only [sNext, q3, q2, q1]; simpa using hauth73) ?_
      · rw [hpf'] at hcall; exact hcall
      · intro top auth2 sFin fuel2 hf2 hne2 hpost2
        have hne_p : 0 < nodes.length → 0 < parents.length := by
          intro hpos
          have hlen_p : parents.length = (octStep (nodes.map Prod.fst)).1.length := by
            have := congrArg List.length hpf'; simpa using this
          rw [hlen_p]; exact octStep_pos_of_pos (nodes.map Prod.fst) (by simpa using hpos)
        exact hcont top auth2 sFin fuel2 (by rw [hpf'] at hf2; rw [hnodes_eq]; omega) (fun h => hne2 (hne_p h)) hpost2

/-- **Top-level verified CPS specification of `procOctMerge` (78 insns / 312 B):**
refines `W3.Spec.octClimb pos a 0 nodes auth` with exact compression count `octNodesAux a idxs`
and universal cycle ceiling `8 + 8 * a + 173 * octNodesAux a idxs`. -/
theorem exec_procOctMerge {image : Image} {base : Word}
    (hcode : CodeAt image base procOctMerge)
    (pos : BitVec 43) (a : Nat) (nodes : List (Nat × Bytes 16))
    (authPtr : Word) (auth : List (Bytes 16))
    (ha : a < 2 ^ 16) (hn : nodes.length ≤ 16)
    (hpw : (nodes.map Prod.fst).Pairwise (· < ·))
    (hlt : ∀ p ∈ nodes, p.1 < 2 ^ 17)
    (hsz : octSizeAux a (nodes.map Prod.fst) ≤ auth.length)
    (hal : authPtr.toNat % 8 = 0)
    (hptr : authPtr.toNat + 16 * auth.length ≤ ADDR_HASH_IN)
    (fuel maxRestCyc : Nat) (s : MachineState)
    (hfuel : 8 + 8 * a + 44 * octNodesAux a (nodes.map Prod.fst) ≤ fuel)
    (hpc : s.pc = base)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (ha0 : s.getReg a0 = BitVec.ofNat 64 nodes.length)
    (ha1 : s.getReg a1 = BitVec.ofNat 64 a)
    (ha2 : s.getReg a2 = addrHdrW0 TAG_CP_NODE 0#8 (pos48 pos))
    (ha3 : s.getReg a3 = authPtr)
    (hra : (s.getReg ra).toNat % 2 = 0)
    (hbuf : OctBufAt s 0 nodes)
    (hauth : AuthListAt s authPtr auth)
    (cont : List (Nat × Bytes 16) × List (Bytes 16) → OracleComp HashSpec (Exit × Nat))
    (hcont : ∀ (top : List (Nat × Bytes 16)) (auth' : List (Bytes 16)) (s' : MachineState) (fuel' : Nat),
      fuel - (8 + 8 * a + 44 * octNodesAux a (nodes.map Prod.fst)) ≤ fuel' →
      (0 < nodes.length → 0 < top.length) →
      PostOctMerge s s' top →
      ExecMatches image fuel' s' (cont (top, auth')) maxRestCyc) :
    ExecMatches image fuel s
      (octClimb pos a 0 nodes auth >>= fun r =>
        (fun p => (p.1, octNodesAux a (nodes.map Prod.fst) + p.2)) <$> cont r)
      (8 + 8 * a + 173 * octNodesAux a (nodes.map Prod.fst) + maxRestCyc) := by
  have haddr0 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 0#12 = BitVec.ofNat 64 ADDR_HASH_IN := by decide
  have haddr48 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 48#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 48) := by decide
  have haddr56 : BitVec.ofNat 64 SCRATCH_BASE + signExtend12 56#12 = BitVec.ofNat 64 (ADDR_HASH_IN + 56) := by decide
  let p1 := s.setMem (BitVec.ofNat 64 ADDR_HASH_IN) (addrHdrW0 TAG_CP_NODE 0#8 (pos48 pos))
  have st0 : Steps image s 1 1 (p1.setPC (base + 4#64)) :=
    (Asm.step_sd (codeAt_fetch_at hcode (i := 0) (by rfl) (decode_sd ..) (by simpa using hpc))
      (by rw [hgp, haddr0]; decide)).of_state_eq (by rw [hgp, haddr0, ha2, hpc])
  let p2 := p1.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 48)) 0#64
  have st1 : Steps image (p1.setPC (base + 4#64)) 1 1 (p2.setPC (base + 8#64)) :=
    (Asm.step_sd (codeAt_fetch_at hcode (i := 1) (by rfl) (decode_sd ..) rfl)
      (by dsimp only [p1]; rw [getReg_setPC, getReg_setMem, hgp, haddr48]; decide)).of_state_eq
      (by dsimp only [p2, p1]; rw [getReg_setPC, getReg_setMem, hgp, haddr48, getReg_zero, pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
  let p3 := p2.setMem (BitVec.ofNat 64 (ADDR_HASH_IN + 56)) 0#64
  have st2 : Steps image (p2.setPC (base + 8#64)) 1 1 (p3.setPC (base + 12#64)) :=
    (Asm.step_sd (codeAt_fetch_at hcode (i := 2) (by rfl) (decode_sd ..) rfl)
      (by dsimp only [p2, p1]; rw [getReg_setPC, getReg_setMem, getReg_setMem, hgp, haddr56]; decide)).of_state_eq
      (by dsimp only [p3, p2, p1]; rw [getReg_setPC, getReg_setMem, getReg_setMem, hgp, haddr56, getReg_zero, pc_setPC', setMem_setPC, setPC_setPC, add_word_const])
  let p4 := p3.setReg a4 (BitVec.ofNat 64 nodes.length)
  have st3 : Steps image (p3.setPC (base + 12#64)) 1 1 (p4.setPC (base + 16#64)) :=
    (step_addi (codeAt_fetch_at hcode (i := 3) (by rfl) (decode_addi a4 a0 0#12) rfl)).of_state_eq
      (by dsimp only [p4, p3, p2, p1]; rw [getReg_setPC, getReg_setMem, getReg_setMem, getReg_setMem, ha0,
            signExtend12_zero, BitVec.add_zero, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  let p5 := p4.setReg a5 (BitVec.ofNat 64 a)
  have st4 : Steps image (p4.setPC (base + 16#64)) 1 1 (p5.setPC (base + 20#64)) :=
    (step_addi (codeAt_fetch_at hcode (i := 4) (by rfl) (decode_addi a5 a1 0#12) rfl)).of_state_eq
      (by dsimp only [p5, p4, p3, p2, p1]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setMem, getReg_setMem, getReg_setMem, ha1,
            signExtend12_zero, BitVec.add_zero, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  let s6 := (p5.setReg a6 1#64).setPC (base + 24#64)
  have st5 : Steps image (p5.setPC (base + 20#64)) 1 1 s6 :=
    (step_addi (codeAt_fetch_at hcode (i := 5) (by rfl) (decode_addi a6 zero 1#12) rfl)).of_state_eq
      (by dsimp only [s6]; rw [getReg_zero, signExtend12_one, BitVec.zero_add, pc_setPC', setReg_setPC, setPC_setPC, add_word_const])
  have hpre6 : Steps image s 6 6 s6 :=
    Steps.of_eq (Steps.trans st0 (Steps.trans st1 (Steps.trans st2 (Steps.trans st3 (Steps.trans st4 st5))))) (by omega) (by omega)
  have hHI : ADDR_HASH_IN = 0x2000 := rfl
  have hHO : ADDR_HASH_OUT = 0x2180 := rfl
  have hON : ADDR_OCT_NODES = 0x2420 := rfl
  have hOA : ADDR_OCT_AUX = 0x2520 := rfl
  have hs6_mem_out : ∀ wa : Word, (wa.toNat < ADDR_HASH_IN ∨ ADDR_HASH_IN + 64 ≤ wa.toNat) → s6.getMem wa = s.getMem wa := by
    intro wa hout
    have h0 : wa ≠ BitVec.ofNat 64 ADDR_HASH_IN := by intro h; subst h; revert hout; decide
    have h48 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 48) := by intro h; subst h; revert hout; decide
    have h56 : wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 56) := by intro h; subst h; revert hout; decide
    dsimp only [s6, p5, p4, p3, p2, p1]
    rw [getMem_setPC, getMem_setReg, getMem_setReg, getMem_setReg, getMem_setMem_ne h56, getMem_setMem_ne h48, getMem_setMem_ne h0]
  refine (ExecMatches.of_steps (by omega : 6 ≤ fuel) hpre6
    (maxCyc := 2 + 8 * a + 173 * octNodesAux a (nodes.map Prod.fst) + maxRestCyc) ?_).mono_cycles (by omega)
  refine exec_procOctMerge_outer hcode pos s hra cont maxRestCyc a 0 nodes authPtr auth (fuel - 6) s6
    (by omega) hn hpw hlt hsz hal hptr (by omega) rfl
    (by dsimp only [s6, p5, p4, p3, p2, p1]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setMem, getReg_setMem, getReg_setMem, hgp])
    (by dsimp only [s6, p5, p4, p3, p2, p1]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setMem, getReg_setMem, getReg_setMem, ha3])
    (by dsimp only [s6, p5, p4]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
          getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)])
    (by dsimp only [s6, p5]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide)])
    (by dsimp only [s6]; rw [getReg_setPC, getReg_setReg_eq (by decide)])
    ⟨fun r ha0' ha1' ha2' ha3' ha4' ha5' ha6' ha7' ht0' ht1' ht2' ht3' ht4' ht5' ht6' => by
      dsimp only [s6, p5, p4, p3, p2, p1]
      rw [getReg_setPC, getReg_setReg_ne _ _ _ _ ha6'.symm, getReg_setReg_ne _ _ _ _ ha5'.symm,
        getReg_setReg_ne _ _ _ _ ha4'.symm, getReg_setMem, getReg_setMem, getReg_setMem],
     fun wa hout => hs6_mem_out wa (by omega)⟩
    (by dsimp only [s6, p5, p4, p3, p2, p1]; rw [getMem_setPC, getMem_setReg, getMem_setReg, getMem_setReg,
          getMem_setMem_ne (by decide), getMem_setMem_ne (by decide), getMem_setMem_eq])
    (by dsimp only [s6, p5, p4, p3, p2]; rw [getMem_setPC, getMem_setReg, getMem_setReg, getMem_setReg,
          getMem_setMem_ne (by decide), getMem_setMem_eq])
    (by dsimp only [s6, p5, p4, p3]; rw [getMem_setPC, getMem_setReg, getMem_setReg, getMem_setReg, getMem_setMem_eq])
    (by intro j hj; have hb := hbuf j hj; simp only [Nat.zero_add] at hb ⊢
        have htN1 : (BitVec.ofNat 64 (ADDR_OCT_NODES + 16 * j) + 8#64).toNat = ADDR_OCT_NODES + 16 * j + 8 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact ⟨by rw [hs6_mem_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), hb.1],
               by rw [hs6_mem_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), hb.2.1],
               by rw [hs6_mem_out _ (by rw [htN1]; omega), hb.2.2]⟩)
    (by intro j hj; have ha' := hauth j hj
        have ht0 : (authPtr + BitVec.ofNat 64 (16 * j)).toNat = authPtr.toNat + 16 * j := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        have ht1 : (authPtr + BitVec.ofNat 64 (16 * j) + 8#64).toNat = authPtr.toNat + 16 * j + 8 := by
          rw [BitVec.toNat_add, ht0, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
        exact ⟨by rw [hs6_mem_out _ (by rw [ht0]; omega), ha'.1], by rw [hs6_mem_out _ (by rw [ht1]; omega), ha'.2]⟩)
    (fun top auth' s' fuel' hf' hne' hpost => hcont top auth' s' fuel' (by omega) hne' hpost)

end ShrincsGolfCandidate.W3.Ref

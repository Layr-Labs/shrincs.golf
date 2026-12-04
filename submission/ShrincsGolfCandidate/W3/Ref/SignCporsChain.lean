import ShrincsGolfCandidate.W3.Ref.SignBlocks
import ShrincsGolfCandidate.W3.Ref.SignHt
import ShrincsGolfCandidate.W3.Ref.CporsMath
import ShrincsGolfCandidate.W3.Ref.SignHtDriver
import ShrincsGolfCandidate.W3.Spec.Cpors

/-!
# Wave 3 (`B2`, `S = 3,939 B`) Sign CPORS & Octopus Harvest Refinement (`SignCpors`)

Exact trace refinement and universal step/cycle bounds for the CPORS signing phase of
`W3.Prog.Sign.signImage` (`IDX_cporsOk = 157` through `IDX_htLoop = 213`, calling
`procCporsTree = 284` and `procCporsChain2 = 432`):
1. `exec_cporsChain2` (`idx 432..486`) matching `W3.Spec.cpLeaf` (`2` compressions),
   conditionally harvesting `x₀` or `x₁` into `0x0090 + 16 * kptr` and advancing `0x3370`.
2. `exec_cporsTree` (`idx 284..431`) by induction on `t ∈ 0..16`, matching `W3.Spec.cpTree`
   (`7 * 2^t - 1` compressions), harvesting `cp.chain` and appending `subOctLvl` to `OCT_LVL[0..16]`.
3. `exec_octEmit_and_pad` (`idx 190..209`): copies `OCT_LVL[0..16]` into `[0x0120 .. 0x06E0)` via
   `procMemcpyWords` and zero-pads unused slots, establishing `PreSigWordsLoaded rlo (cpHarvest tab sorted)`.
4. `exec_signCpors` (`IDX_cporsOk = 157` -> `IDX_htLoop = 213`): full handoff from `SignPre` to
   `SignHtDriver.exec_htSign_and_halt` matching `W3.Spec.cpSign`.
-/

namespace ShrincsGolfCandidate.W3.Ref.SignCpors
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 MachineState OracleComp
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Asm
open ShrincsGolfCandidate.W3.Prog.Sign
open ShrincsGolfCandidate.W3.Ref.KeygenBlocks
open ShrincsGolfCandidate.W3.Ref.SignBlocks
open ShrincsGolfCandidate.W3.Ref.SignHt
open ShrincsGolfCandidate.W3.Ref.CporsMath
open ShrincsGolfCandidate.W3.Ref.SignHtDriver

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-! ### 1. Pure helpers: `kCount`, `subOctLvl` length independence, and `hdrW1` bridges -/

/-- Number of sorted fields with leaf index `< limit`. -/
def kCount (sorted : List Nat) (limit : Nat) : Nat :=
  (sorted.filter (fun f => decide (f / 2 < limit))).length

/-- Dummy `CpTab` used only to express tab-independent Octopus level counts. -/
def dummyCpTab : CpTab := ⟨fun _ _ => 0#128, fun _ _ => 0#128⟩

theorem subOctLvl_length_indep (tab₁ tab₂ : CpTab) (idxs : List Nat) :
    ∀ (t sp l : Nat), (subOctLvl tab₁ idxs t sp l).length = (subOctLvl tab₂ idxs t sp l).length
  | 0, sp, l => by
    simp only [subOctLvl]
    split_ifs <;> rfl
  | t + 1, sp, l => by
    simp only [subOctLvl]
    split_ifs <;> try rfl
    simp only [List.length_append,
      subOctLvl_length_indep tab₁ tab₂ idxs t sp l,
      subOctLvl_length_indep tab₁ tab₂ idxs t (sp + 2 ^ t) l]

theorem subOctLvl_eq_nil_of_gt (tab : CpTab) (idxs : List Nat) :
    ∀ (t sp l : Nat), t < l → subOctLvl tab idxs t sp l = []
  | 0, sp, l, h => by simp [subOctLvl, show l ≠ 0 by omega]
  | t + 1, sp, l, h => by
    simp [subOctLvl, show ¬ (l < t + 1) by omega, show l ≠ t + 1 by omega]

theorem subOctLvl_congr (tab₁ tab₂ : CpTab) (idxs : List Nat) :
    ∀ (t sp l : Nat),
      sp % 2 ^ t = 0 →
      (∀ l' n, l' ≤ t → 2 * sp ≤ n * 2 ^ l' → n * 2 ^ l' < 2 * (sp + 2 ^ t) →
        tab₁.node l' n = tab₂.node l' n) →
      subOctLvl tab₁ idxs t sp l = subOctLvl tab₂ idxs t sp l
  | 0, sp, l, _, h => by
    simp only [subOctLvl]
    split_ifs <;> try rfl
    · congr 1; exact h 0 (2 * sp) (by omega) (by simp) (by simp)
    · congr 1; exact h 0 (2 * sp + 1) (by omega) (by simp) (by simp; omega)
  | t + 1, sp, l, hsp_al, h => by
    have hsp_t : sp % 2 ^ t = 0 := by
      have hdiv : 2 ^ t ∣ 2 ^ (t + 1) := Nat.pow_dvd_pow 2 (by omega)
      exact Nat.mod_eq_zero_of_dvd (dvd_trans hdiv (Nat.dvd_of_mod_eq_zero hsp_al))
    have hsp_r : (sp + 2 ^ t) % 2 ^ t = 0 := by rw [Nat.add_mod_right]; exact hsp_t
    have hsp_mul : sp / 2 ^ t * 2 ^ (t + 1) = 2 * sp := by
      have hq : sp / 2 ^ t * 2 ^ t = sp := by
        have := Nat.div_add_mod sp (2 ^ t); rw [hsp_t, Nat.add_zero, Nat.mul_comm] at this; exact this
      rw [Nat.pow_succ, ← Nat.mul_assoc, hq, Nat.mul_comm]
    simp only [subOctLvl]
    split_ifs <;> try rfl
    · congr 1
      · exact subOctLvl_congr tab₁ tab₂ idxs t sp l hsp_t (fun l' n hl' hlo hhi =>
          h l' n (by omega) hlo (by have : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega))
      · exact subOctLvl_congr tab₁ tab₂ idxs t (sp + 2 ^ t) l hsp_r (fun l' n hl' hlo hhi =>
          h l' n (by omega) (by omega) (by rw [Nat.pow_succ]; omega))
    · congr 1
      refine h (t + 1) (sp / 2 ^ t) (le_refl _) (by rw [hsp_mul]) ?_
      rw [hsp_mul]
      have : 0 < 2 ^ (t + 1) := by positivity
      omega
    · congr 1
      refine h (t + 1) (sp / 2 ^ t + 1) (le_refl _) ?_ ?_
      · rw [Nat.add_mul, Nat.one_mul, hsp_mul]; omega
      · rw [Nat.add_mul, Nat.one_mul, hsp_mul, Nat.pow_succ]
        have : 0 < 2 ^ t := by positivity
        omega

private theorem ascStrict_getD_lt : ∀ (xs : List Nat) (_ : ascStrict xs = true) (i j : Nat),
    i < j → j < xs.length → xs.getD i 0 < xs.getD j 0
  | [], _, _, _, _, hj => by simp at hj
  | [_], _, i, j, hij, hj => by simp at hj; omega
  | x :: y :: rest, hasc, i, j, hij, hj => by
    rw [ascStrict] at hasc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hasc
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => simpa [List.getD] using hasc.1
        | succ j'' =>
          have ih := ascStrict_getD_lt (y :: rest) hasc.2 0 (j'' + 1) (by omega)
            (by simp only [List.length_cons] at hj ⊢; omega)
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at ih
          exact Nat.lt_trans hasc.1 ih
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact ascStrict_getD_lt (y :: rest) hasc.2 i' j' (by omega)
          (by simp only [List.length_cons] at hj ⊢; omega)

private theorem sorted_idx_strict_mono (sorted : List Nat)
    (hasc : ascStrict (sorted.map (· / 2)) = true)
    (i j : Nat) (hij : i < j) (hj : j < sorted.length) :
    (sorted.getD i 0) / 2 < (sorted.getD j 0) / 2 := by
  have h := ascStrict_getD_lt (sorted.map (· / 2)) hasc i j hij (by simpa using hj)
  have hget : ∀ k < sorted.length, (sorted.map (· / 2)).getD k 0 = (sorted.getD k 0) / 2 := by
    intro k hk
    simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
  rw [hget i (by omega), hget j hj] at h
  exact h

theorem kCount_aux (sorted : List Nat) (hasc : ascStrict (sorted.map (· / 2)) = true)
    (limit : Nat) :
    ∀ j < sorted.length, j < kCount sorted limit ↔ (sorted.getD j 0) / 2 < limit := by
  unfold kCount
  induction sorted with
  | nil => intro j hj; simp at hj
  | cons x rest ih =>
    have hasc_rest : ascStrict (rest.map (· / 2)) = true := by
      cases rest with
      | nil => rw [List.map_nil, ascStrict]
      | cons y r =>
        simp only [List.map_cons] at hasc ⊢
        rw [ascStrict] at hasc
        exact (Bool.and_eq_true _ _ |>.mp hasc).2
    intro j hj
    simp only [List.filter_cons]
    by_cases hx : x / 2 < limit
    · simp only [hx, decide_true, ite_true, List.length_cons]
      cases j with
      | zero => simp [List.getD, hx]
      | succ j' =>
        simp only [List.getD, List.getElem?_cons_succ]
        have := ih hasc_rest j' (by simp at hj; omega)
        simp only [List.getD] at this
        omega
    · simp only [hx, decide_false, Bool.false_eq_true, ite_false]
      -- Since x / 2 ≥ limit and strict ascending, ALL elements of rest have f / 2 > x / 2 ≥ limit!
      have hfilt_nil : rest.filter (fun f => decide (f / 2 < limit)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro f hf
        obtain ⟨idx, hidx, hfeq⟩ := List.getElem_of_mem hf
        have hlt := sorted_idx_strict_mono (x :: rest) hasc 0 (idx + 1) (by omega) (by simp; omega)
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_eq_getElem hidx, Option.getD_some, hfeq] at hlt
        simp only [decide_eq_true_eq]; omega
      rw [hfilt_nil, List.length_nil]
      cases j with
      | zero => simp [List.getD, hx]
      | succ j' =>
        have hlt := sorted_idx_strict_mono (x :: rest) hasc 0 (j' + 1) (by omega) hj
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hlt
        simp only [List.getD]
        omega

theorem kCount_le_len (sorted : List Nat) (limit : Nat) : kCount sorted limit ≤ sorted.length :=
  List.length_filter_le _ _

theorem kCount_zero (sorted : List Nat) : kCount sorted 0 = 0 := by
  unfold kCount
  have : sorted.filter (fun f => decide (f / 2 < 0)) = [] := by
    rw [List.filter_eq_nil_iff]; intro f _; simp
  rw [this]; rfl

theorem kCount_top (sorted : List Nat) (hbound : ∀ f ∈ sorted, f < 2 ^ 18) :
    kCount sorted (2 ^ 17) = sorted.length := by
  unfold kCount
  have : sorted.filter (fun f => decide (f / 2 < 2 ^ 17)) = sorted := by
    rw [List.filter_eq_self]
    intro f hf; have := hbound f hf; simp; omega
  rw [this]

theorem kCount_step_hit (sorted : List Nat) (hasc : ascStrict (sorted.map (· / 2)) = true)
    (g : Nat) (hlt : kCount sorted g < sorted.length)
    (hhit : (sorted.getD (kCount sorted g) 0) / 2 = g) :
    kCount sorted (g + 1) = kCount sorted g + 1 ∧
    (sorted.map (· / 2)).any (fun x => decide (x = g)) = true := by
  have hk_le : kCount sorted (g + 1) ≤ sorted.length := kCount_le_len sorted (g + 1)
  have h1 : kCount sorted g < kCount sorted (g + 1) :=
    (kCount_aux sorted hasc (g + 1) (kCount sorted g) hlt).mpr (by omega)
  have h2 : ¬ (kCount sorted g + 1 < kCount sorted (g + 1)) := by
    intro hgt
    have hlt1 : kCount sorted g + 1 < sorted.length := by omega
    have hval := (kCount_aux sorted hasc (g + 1) (kCount sorted g + 1) hlt1).mp hgt
    have hmono := sorted_idx_strict_mono sorted hasc (kCount sorted g) (kCount sorted g + 1) (by omega) hlt1
    omega
  refine ⟨by omega, ?_⟩
  rw [List.any_eq_true]
  refine ⟨g, ?_, by simp⟩
  rw [List.mem_map]
  refine ⟨sorted[kCount sorted g]'hlt, List.getElem_mem hlt, ?_⟩
  simpa [List.getD, List.getElem?_eq_getElem hlt] using hhit

theorem kCount_step_miss_eq (sorted : List Nat) (hasc : ascStrict (sorted.map (· / 2)) = true)
    (g : Nat) (heq : kCount sorted g = sorted.length) :
    kCount sorted (g + 1) = sorted.length ∧
    (sorted.map (· / 2)).any (fun x => decide (x = g)) = false := by
  have hall : ∀ j < sorted.length, (sorted.getD j 0) / 2 < g := fun j hj =>
    (kCount_aux sorted hasc g j hj).mp (by omega)
  refine ⟨?_, ?_⟩
  · have hle := kCount_le_len sorted (g + 1)
    have hge : sorted.length ≤ kCount sorted (g + 1) := by
      by_contra hlt; push Not at hlt
      have := (kCount_aux sorted hasc (g + 1) (kCount sorted (g + 1)) hlt).mpr (by
        have := hall (kCount sorted (g + 1)) hlt; omega)
      omega
    omega
  · rw [List.any_eq_false]
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨f, hf, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    have := hall j hj
    simp only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
    simp; omega

theorem kCount_step_miss_ne (sorted : List Nat) (hasc : ascStrict (sorted.map (· / 2)) = true)
    (g : Nat) (hlt : kCount sorted g < sorted.length)
    (hne : (sorted.getD (kCount sorted g) 0) / 2 ≠ g) :
    kCount sorted (g + 1) = kCount sorted g ∧
    (sorted.map (· / 2)).any (fun x => decide (x = g)) = false := by
  have hge_k : g ≤ (sorted.getD (kCount sorted g) 0) / 2 := by
    by_contra hlt_k; push Not at hlt_k
    have := (kCount_aux sorted hasc g (kCount sorted g) hlt).mpr hlt_k
    omega
  have hgt_k : g < (sorted.getD (kCount sorted g) 0) / 2 := by omega
  refine ⟨?_, ?_⟩
  · have hle : kCount sorted (g + 1) ≤ kCount sorted g := by
      by_contra hgt; push Not at hgt
      have := (kCount_aux sorted hasc (g + 1) (kCount sorted g) hlt).mp hgt
      omega
    have hge : kCount sorted g ≤ kCount sorted (g + 1) := by
      by_contra hlt'; push Not at hlt'
      have h1 := (kCount_aux sorted hasc g (kCount sorted (g + 1)) (by omega)).mp hlt'
      have h2 := (kCount_aux sorted hasc (g + 1) (kCount sorted (g + 1)) (by omega)).mpr (by omega)
      omega
    omega
  · rw [List.any_eq_false]
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨f, hf, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    by_cases hjk : j < kCount sorted g
    · have h1 := (kCount_aux sorted hasc g j hj).mp hjk
      simp only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some] at h1
      simp; omega
    · by_cases hjeq : j = kCount sorted g
      · subst hjeq
        simp only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some] at hne
        simp [hne]
      · have hmono := sorted_idx_strict_mono sorted hasc (kCount sorted g) j (by omega) hj
        simp only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some] at hmono hgt_k
        simp; omega

theorem subHas_zero (sp : Nat) (idxs : List Nat) :
    subHas 0 sp idxs =
      (idxs.any (fun x => decide (x = 2 * sp)) || idxs.any (fun x => decide (x = 2 * sp + 1))) := by
  unfold subHas
  induction idxs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.any_cons, ih]
    by_cases h0 : x = 2 * sp
    · subst h0; simp
    · by_cases h1 : x = 2 * sp + 1
      · subst h1
        have hok : decide (2 * sp ≤ 2 * sp + 1 ∧ 2 * sp + 1 < 2 * (sp + 2 ^ 0)) = true := by
          rw [decide_eq_true_eq]; omega
        rw [hok]; simp
      · have hnot : ¬ (2 * sp ≤ x ∧ x < 2 * (sp + 2 ^ 0)) := by omega
        simp [h0, h1, show ¬ (2 * sp ≤ x ∧ x < 2 * (sp + 1)) by omega]

theorem subHas_succ (t sp : Nat) (idxs : List Nat) :
    subHas (t + 1) sp idxs = (subHas t sp idxs || subHas t (sp + 2 ^ t) idxs) := by
  unfold subHas
  induction idxs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.any_cons, ih]
    have hiff : (2 * sp ≤ x ∧ x < 2 * (sp + 2 ^ (t + 1))) ↔
        ((2 * sp ≤ x ∧ x < 2 * (sp + 2 ^ t)) ∨ (2 * (sp + 2 ^ t) ≤ x ∧ x < 2 * (sp + 2 ^ t + 2 ^ t))) := by
      rw [Nat.pow_succ]; omega
    by_cases hL : 2 * sp ≤ x ∧ x < 2 * (sp + 2 ^ t)
    · have hAll : 2 * sp ≤ x ∧ x < 2 * (sp + 2 ^ (t + 1)) := hiff.mpr (Or.inl hL)
      simp [hL, hAll]
    · by_cases hR : 2 * (sp + 2 ^ t) ≤ x ∧ x < 2 * (sp + 2 ^ t + 2 ^ t)
      · have hAll : 2 * sp ≤ x ∧ x < 2 * (sp + 2 ^ (t + 1)) := hiff.mpr (Or.inr hR)
        simp [hR, hAll]
      · have hNot : ¬ (2 * sp ≤ x ∧ x < 2 * (sp + 2 ^ (t + 1))) := fun h => by
          rcases hiff.mp h with h1 | h2
          · exact hL h1
          · exact hR h2
        simp [hL, hR, hNot]

theorem toNat_hdrW1 (w0 w1 w2 w3 : BitVec 16) :
    (hdrW1 w0 w1 w2 w3).toNat = w0.toNat + 2 ^ 16 * w1.toNat + 2 ^ 32 * w2.toNat + 2 ^ 48 * w3.toNat := by
  unfold hdrW1
  simp only [BitVec.toNat_cast, toNat_leCat]
  ring

theorem hdrW1_cpChain_step0 (g : Nat) (hg : g < 2 ^ 17) :
    BitVec.ofNat 64 g = hdrW1 (addr16 g) (addr16 (g / 2 ^ 16)) (addr16 0) 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_hdrW1]
  simp only [addr16, BitVec.toNat_ofNat, show (0 : BitVec 16).toNat = 0 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : g < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g / 2 ^ 16 < 2 ^ 16)]
  omega

theorem hdrW1_cpChain_step1 (g : Nat) (hg : g < 2 ^ 17) :
    (((1#64 : Word) <<< ((32#64 : Word).toNat % 64)) ||| BitVec.ofNat 64 g) =
      hdrW1 (addr16 g) (addr16 (g / 2 ^ 16)) (addr16 1) 0 := by
  change ((1#64 : Word) <<< 32) ||| BitVec.ofNat 64 g = _
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : (hdrW1 (addr16 g) (addr16 (g / 2 ^ 16)) (addr16 1) 0).toNat = g + 2 ^ 32 := by
    rw [toNat_hdrW1]; simp only [addr16, BitVec.toNat_ofNat, show (0 : BitVec 16).toNat = 0 from rfl]
    rw [Nat.mod_eq_of_lt (by omega : g / 2 ^ 16 < 2 ^ 16)]; omega
  have hbv : hdrW1 (addr16 g) (addr16 (g / 2 ^ 16)) (addr16 1) 0 = BitVec.ofNat 64 (g + 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hbv]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and]
  by_cases h32 : i < 32
  · have hdiv : (g + 2 ^ 32).testBit i = g.testBit i := by
      have hpow : 2 ^ 32 = 2 ^ i * 2 ^ (32 - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hq : (g + 2 ^ 32) / 2 ^ i = g / 2 ^ i + 2 ^ (32 - i) := by
        rw [hpow, Nat.mul_comm (2 ^ i), Nat.add_mul_div_right _ _ (by positivity)]
      rw [hq, Nat.and_comm, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod]
      have hev : 2 ∣ 2 ^ (32 - i) := ⟨2 ^ (31 - i), by rw [show 32 - i = (31 - i) + 1 by omega, Nat.pow_succ']⟩
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hev, Nat.add_zero, Nat.mod_mod]
    simp only [h32, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
    exact hdiv.symm
  · have hg0 : g.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) (by omega : 17 ≤ i)))
    have hdiv : (g + 2 ^ 32).testBit i = (1 : Nat).testBit (i - 32) := by
      have hpow : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, ← Nat.div_div_eq_div_mul]
      have hq : (g + 2 ^ 32) / 2 ^ 32 = 1 := by omega
      rw [hq]
    simp only [h32, decide_false, Bool.not_false, Bool.true_and, hg0, Bool.or_false,
      show i - 32 < 64 by omega, decide_true]
    exact hdiv.symm

theorem hdrW1_cpNode (h nodeIdx : Nat) (hh : h < 2 ^ 16) (hn : nodeIdx < 2 ^ 16) :
    ((BitVec.ofNat 64 nodeIdx <<< ((16#64 : Word).toNat % 64)) ||| BitVec.ofNat 64 h) =
      hdrW1 (addr16 h) (addr16 nodeIdx) 0 0 := by
  change (BitVec.ofNat 64 nodeIdx <<< 16) ||| BitVec.ofNat 64 h = _
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hto : (hdrW1 (addr16 h) (addr16 nodeIdx) 0 0).toNat = h + 2 ^ 16 * nodeIdx := by
    rw [toNat_hdrW1]; simp only [addr16, BitVec.toNat_ofNat, show (0 : BitVec 16).toNat = 0 from rfl]
    rw [Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hn]; omega
  have hbv : hdrW1 (addr16 h) (addr16 nodeIdx) 0 0 = BitVec.ofNat 64 (h + 2 ^ 16 * nodeIdx) := by
    apply BitVec.eq_of_toNat_eq
    rw [hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hbv]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and]
  by_cases h16 : i < 16
  · have hdiv : (h + 2 ^ 16 * nodeIdx).testBit i = h.testBit i := by
      have hpow : 2 ^ 16 = 2 ^ i * 2 ^ (16 - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hq : (h + 2 ^ 16 * nodeIdx) / 2 ^ i = h / 2 ^ i + 2 ^ (16 - i) * nodeIdx := by
        have : 2 ^ 16 * nodeIdx = (2 ^ (16 - i) * nodeIdx) * 2 ^ i := by rw [hpow]; ring
        rw [this, Nat.add_mul_div_right _ _ (by positivity)]
      rw [hq, Nat.and_comm, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod]
      have hev : 2 ∣ 2 ^ (16 - i) * nodeIdx :=
        dvd_mul_of_dvd_left ⟨2 ^ (15 - i), by rw [show 16 - i = (15 - i) + 1 by omega, Nat.pow_succ']⟩ _
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hev, Nat.add_zero, Nat.mod_mod]
    simp only [h16, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
    exact hdiv.symm
  · have hh0 : h.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hh (Nat.pow_le_pow_right (by omega) (by omega : 16 ≤ i)))
    have hdiv : (h + 2 ^ 16 * nodeIdx).testBit i = nodeIdx.testBit (i - 16) := by
      have hpow : 2 ^ i = 2 ^ 16 * 2 ^ (i - 16) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, ← Nat.div_div_eq_div_mul]
      have hq : (h + 2 ^ 16 * nodeIdx) / 2 ^ 16 = nodeIdx := by omega
      rw [hq]
    simp only [h16, decide_false, Bool.not_false, Bool.true_and, hh0, Bool.or_false,
      show i - 16 < 64 by omega, decide_true]
    exact hdiv.symm

/-! ### 2. Memory invariants & frame predicates -/

/-- The 9 sorted 18-bit CPORS fields stored at `SIGN_CPORS_F = 0x3380..0x33C7`. -/
def CporsFLoaded (sorted : List Nat) (s : MachineState) : Prop :=
  ∀ j : Fin 9, s.getMem (BitVec.ofNat 64 (0x3380 + 8 * j.val)) = BitVec.ofNat 64 (sorted.getD j.val 0)

/-- Per-level harvested Octopus nodes in `OCT_LVL_CNT = 0x3500..0x3587` and
`OCT_LVL[l] = 0x4000 + 256*l + 16*i`. -/
def OctLvlLoaded (lvlNodes : Nat → List (Bytes 16)) (s : MachineState) : Prop :=
  ∀ l : Fin 17,
    (lvlNodes l.val).length ≤ 16 ∧
    s.getMem (BitVec.ofNat 64 (0x3500 + 8 * l.val)) = BitVec.ofNat 64 (lvlNodes l.val).length ∧
    ∀ i (hi : i < (lvlNodes l.val).length),
      s.getMem (BitVec.ofNat 64 (0x4000 + 256 * l.val + 16 * i)) = lo64 ((lvlNodes l.val)[i]) ∧
      s.getMem (BitVec.ofNat 64 (0x4000 + 256 * l.val + 16 * i + 8)) = hi64 ((lvlNodes l.val)[i])

/-- Harvested CPORS chain values for all targets `j : Fin 9` whose leaf index lies in `[lo, hi)`. -/
def CpChainRangeLoaded (sorted : List Nat) (tab : CpTab) (lo hi : Nat) (s : MachineState) : Prop :=
  ∀ j : Fin 9, lo ≤ (sorted.getD j.val 0) / 2 → (sorted.getD j.val 0) / 2 < hi →
    let f := sorted.getD j.val 0
    s.getMem (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_CHAIN + 16 * j.val)) =
      lo64 (tab.chain (f / 2) (f % 2)) ∧
    s.getMem (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_CHAIN + 16 * j.val + 8)) =
      hi64 (tab.chain (f / 2) (f % 2))

/-- Memory outside all regions written by `procCporsChain2` when `kptr` is the current target slot. -/
def OutsideCpChain (kptr : Nat) (a : Word) : Prop :=
  a ≠ BitVec.ofNat 64 (0x90 + 16 * kptr) ∧
  a ≠ BitVec.ofNat 64 (0x90 + 16 * kptr + 8) ∧
  (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) ∧
  (a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) ∧
  a ≠ 0x3370#64

/-- Memory outside all regions written by `procCporsTree` (preserving `sk`, `R_lo`,
chain slots `< kLo`, `rhc`, `pos`, `SIGN_CPORS_F`, and caller stack `≥ spNat`). -/
def OutsideCpTree (spNat kLo : Nat) (a : Word) : Prop :=
  (a.toNat < 0x90 + 16 * kLo ∨ 0x130 ≤ a.toNat) ∧
  (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) ∧
  a ≠ 0x3370#64 ∧
  (a.toNat < 0x3500 ∨ 0x3588 ≤ a.toNat) ∧
  (a.toNat < 0x4000 ∨ 0x5100 ≤ a.toNat) ∧
  (a.toNat < 0xF00000 ∨ spNat ≤ a.toNat)

theorem blocks_qPrf2Cp (pos : BitVec 48) (p : BitVec 16) (sk : SecretKey) :
    (qPrf2Cp pos p sk).blocks = 1 := rfl

theorem blocks_qCpChain (pos : BitVec 48) (lo hi st : BitVec 16) (x : Bytes 16) :
    (qCpChain pos lo hi st x).blocks = 1 := rfl

theorem blocks_qCpNode (pos : BitVec 48) (h n : BitVec 16) (l r : Bytes 16) :
    (qCpNode pos h n l r).blocks = 1 := rfl

theorem add_allOnes_eq (n : Nat) (_hn : n < 2 ^ 64 - 1) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem kCount_mono (sorted : List Nat) (hasc : ascStrict (sorted.map (· / 2)) = true)
    {a b : Nat} (hab : a ≤ b) : kCount sorted a ≤ kCount sorted b := by
  by_contra hgt; push Not at hgt
  have hlt_len : kCount sorted b < sorted.length := lt_of_lt_of_le hgt (kCount_le_len sorted a)
  have h1 := (kCount_aux sorted hasc a (kCount sorted b) hlt_len).mp hgt
  have h2 := (kCount_aux sorted hasc b (kCount sorted b) hlt_len).mpr (by omega)
  omega

theorem eq_kCount_of_div_eq (sorted : List Nat) (hasc : ascStrict (sorted.map (· / 2)) = true)
    (j : Nat) (hj : j < sorted.length) (g : Nat) (heq : (sorted.getD j 0) / 2 = g) :
    j = kCount sorted g ∧ (sorted.map (· / 2)).any (fun x => decide (x = g)) = true := by
  have hge : kCount sorted g ≤ j := by
    by_contra hlt; push Not at hlt
    have := (kCount_aux sorted hasc g j hj).mp hlt
    omega
  have hle : j ≤ kCount sorted g := by
    by_contra hgt; push Not at hgt
    have hlt_k : kCount sorted g < sorted.length := by omega
    have hmono := sorted_idx_strict_mono sorted hasc (kCount sorted g) j hgt hj
    have h2 := (kCount_aux sorted hasc g (kCount sorted g) hlt_k).mpr (by omega)
    omega
  refine ⟨by omega, ?_⟩
  rw [List.any_eq_true]
  refine ⟨g, ?_, by simp⟩
  rw [List.mem_map]
  refine ⟨sorted[j]'hj, List.getElem_mem hj, ?_⟩
  simpa [List.getD, List.getElem?_eq_getElem hj] using heq

private theorem calleeSaved_of_toState_eq {s s' : MachineState}
    (h : s'.getReg sp = s.getReg sp ∧ s'.getReg gp = s.getReg gp ∧
         s'.getReg s0 = s.getReg s0 ∧ s'.getReg s1 = s.getReg s1 ∧
         s'.getReg s2 = s.getReg s2 ∧ s'.getReg s3 = s.getReg s3 ∧
         s'.getReg s4 = s.getReg s4 ∧ s'.getReg s5 = s.getReg s5 ∧
         s'.getReg s6 = s.getReg s6 ∧ s'.getReg s7 = s.getReg s7 ∧
         s'.getReg s8 = s.getReg s8 ∧ s'.getReg s9 = s.getReg s9 ∧
         s'.getReg s10 = s.getReg s10 ∧ s'.getReg s11 = s.getReg s11) :
    CalleeSavedEq s s' := h

theorem calleeSaved_setPC (s : MachineState) (pc' : Word) :
    CalleeSavedEq s (s.setPC pc') :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. `procCporsChain2` (`idx 432..486`) exact refinement to `W3.Spec.cpLeaf` -/

def S_CP_CHAIN2_PRE_MAX : Nat :=
  blkCpCh2Setup.res.steps + 1 + blkCpCh2ChkIdx.res.steps + 1 +
  blkCpCh2Match.res.steps + 1 + blkCpCh2Harv0.res.steps

def S_CP_CHAIN2_POST_MAX : Nat :=
  blkCpCh2Step0Pre.res.steps + 1 + blkCpCh2Step0Post.res.steps + 1 +
  blkCpCh2Harv1.res.steps + blkCpCh2Step1Pre.res.steps + 1 +
  blkCpCh2Step1Post.res.steps + 1

def C_CP_CHAIN2_POST_MAX : Nat :=
  blkCpCh2Step0Pre.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkCpCh2Step0Post.res.cycles + 1 +
  blkCpCh2Harv1.res.cycles + blkCpCh2Step1Pre.res.cycles + ORACLE_QUERY_RISCV_CYCLES +
  blkCpCh2Step1Post.res.cycles + 1

def S_CP_CHAIN2_MAX : Nat := S_CP_CHAIN2_PRE_MAX + S_CP_CHAIN2_POST_MAX
def C_CP_CHAIN2_MAX : Nat := S_CP_CHAIN2_PRE_MAX + C_CP_CHAIN2_POST_MAX

private theorem blkCpCh2Setup_spec (s : MachineState) :
    let st := blkCpCh2Setup.res.toState s
    st.pc = pcAt 445 ∧
    st.getReg ra = s.getReg ra ∧
    st.getReg a2 = s.getReg a2 ∧
    st.getReg a3 = s.getReg a3 ∧
    st.getReg a4 = s.getReg a0 ∧
    st.getReg a5 = 0#64 ∧
    st.getReg t6 = 2#64 ∧
    st.getReg t0 = s.getMem 0x3370#64 ∧
    st.getReg t1 = 9#64 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpCh2Setup_mem (s : MachineState) :
    let s1 := blkCpCh2Setup.res.toState s
    s1.getMem 0x2000#64 = (s.getReg s10 ||| 9#64) ∧
    s1.getMem 0x2010#64 = s.getReg a2 ∧
    s1.getMem 0x2018#64 = s.getReg a3 ∧
    s1.getMem 0x2020#64 = 0#64 ∧
    s1.getMem 0x2028#64 = 0#64 ∧
    s1.getMem 0x2030#64 = 0#64 ∧
    s1.getMem 0x2038#64 = 0#64 ∧
    (∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) → s1.getMem a = s.getMem a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Setup.res]
    rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_ne _ _ _ _ _ (by decide),
        memEval_const_ne _ _ _ _ _ (by decide), memEval_const_ne _ _ _ _ _ (by decide),
        memEval_const_ne _ _ _ _ _ (by decide), memEval_const_ne _ _ _ _ _ (by decide),
        memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Setup.res]
    rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_ne _ _ _ _ _ (by decide),
        memEval_const_ne _ _ _ _ _ (by decide), memEval_const_ne _ _ _ _ _ (by decide),
        memEval_const_ne _ _ _ _ _ (by decide), memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Setup.res]
    rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_ne _ _ _ _ _ (by decide),
        memEval_const_ne _ _ _ _ _ (by decide), memEval_const_ne _ _ _ _ _ (by decide),
        memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Setup.res]
    rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_ne _ _ _ _ _ (by decide),
        memEval_const_ne _ _ _ _ _ (by decide), memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Setup.res]
    rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_ne _ _ _ _ _ (by decide),
        memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Setup.res]
    rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Setup.res]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · intro a ha
    refine Result.toState_getMem_frame blkCpCh2Setup.res s a ?_
    intro p hp; simp only [blkCpCh2Setup.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · intro heq; have ht := congrArg BitVec.toNat heq; simp only [Addr.eval, BitVec.toNat_ofNat] at ht
      rcases ha with h | h <;> omega

private theorem blkCpCh2ChkIdx_spec (s : MachineState) :
    let st := blkCpCh2ChkIdx.res.toState s
    st.pc = pcAt 450 ∧
    st.getReg ra = s.getReg ra ∧
    st.getReg a2 = s.getReg a2 ∧ st.getReg a3 = s.getReg a3 ∧
    st.getReg a4 = s.getReg a4 ∧ st.getReg a5 = s.getReg a5 ∧
    st.getReg t0 = s.getReg t0 ∧ st.getReg t6 = s.getReg t6 ∧
    st.getReg t2 = s.getMem (BinOp.sll.eval (s.getReg t0) 3#64 + 13184#64) ∧
    st.getReg t3 = (s.getMem (BinOp.sll.eval (s.getReg t0) 3#64 + 13184#64) >>> ((1#64 : Word).toNat % 64)) ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (∀ a : Word, st.getMem a = s.getMem a) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem blkCpCh2Match_spec (s : MachineState) :
    let st := blkCpCh2Match.res.toState s
    st.pc = pcAt 457 ∧
    st.getReg ra = s.getReg ra ∧
    st.getReg a2 = s.getReg a2 ∧ st.getReg a3 = s.getReg a3 ∧
    st.getReg a4 = s.getReg a4 ∧ st.getReg a5 = 1#64 ∧
    st.getReg t6 = (s.getReg t2 &&& 1#64) ∧
    st.getReg a6 = (s.getReg t0 <<< ((4#64 : Word).toNat % 64)) + 0x90#64 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpCh2Match_mem (s : MachineState) :
    let st := blkCpCh2Match.res.toState s
    st.getMem 0x3370#64 = s.getReg t0 + 1#64 ∧
    (∀ a : Word, a ≠ 0x3370#64 → st.getMem a = s.getMem a) := by
  refine ⟨?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Match.res]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · intro a ha
    rw [Result_toState_getMem]; dsimp only [blkCpCh2Match.res]
    rw [memEval_const_ne _ _ _ _ _ ha]; rfl

private theorem blkCpCh2Harv0_spec (s : MachineState) :
    let st := blkCpCh2Harv0.res.toState s
    st.pc = pcAt IDX_cp2Step0 ∧
    st.getReg ra = s.getReg ra ∧
    st.getReg a4 = s.getReg a4 ∧ st.getReg a5 = s.getReg a5 ∧
    st.getReg a6 = s.getReg a6 ∧ st.getReg t6 = s.getReg t6 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpCh2Harv0_mem (s : MachineState) (kptr : Nat) (_hk : kptr < 9)
    (ha6 : s.getReg a6 = BitVec.ofNat 64 (0x90 + 16 * kptr)) :
    let st := blkCpCh2Harv0.res.toState s
    st.getMem (BitVec.ofNat 64 (0x90 + 16 * kptr)) = s.getReg a2 ∧
    st.getMem (BitVec.ofNat 64 (0x90 + 16 * kptr + 8)) = s.getReg a3 ∧
    (∀ a : Word, a ≠ BitVec.ofNat 64 (0x90 + 16 * kptr) →
      a ≠ BitVec.ofNat 64 (0x90 + 16 * kptr + 8) → st.getMem a = s.getMem a) := by
  have h0 : s.getReg a6 + 0#64 = BitVec.ofNat 64 (0x90 + 16 * kptr) := by
    rw [ha6]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have h8 : s.getReg a6 + 8#64 = BitVec.ofNat 64 (0x90 + 16 * kptr + 8) := by
    rw [ha6]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Harv0.res]
    rw [memEval_cons_ne _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval]; rw [show Reg.x16 = a6 from rfl, h8]
          simp [BitVec.toNat_ofNat]; omega),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x16 = a6 from rfl, h0])]
    rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Harv0.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x16 = a6 from rfl, h8])]
    rfl
  · intro a hne0 hne8
    rw [Result_toState_getMem]; dsimp only [blkCpCh2Harv0.res]
    rw [memEval_cons_ne _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval]; rw [show Reg.x16 = a6 from rfl, h8]
          exact fun heq => hne8 (BitVec.eq_of_toNat_eq heq)),
        memEval_cons_ne _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval]; rw [show Reg.x16 = a6 from rfl, h0]
          exact fun heq => hne0 (BitVec.eq_of_toNat_eq heq))]
    rfl

/-- Pure deterministic prefix of `procCporsChain2` (`idx 432 -> IDX_cp2Step0 = 460`). -/
private theorem steps_cpCh2Prefix (pos : BitVec 43) (sorted : List Nat)
    (hlen : sorted.length = 9) (hbound : ∀ f ∈ sorted, f < 2 ^ 18)
    (hasc : ascStrict (sorted.map (· / 2)) = true)
    (g : Nat) (hg : g < 2 ^ 17) (x0 : Bytes 16) (s : MachineState)
    (hpc : s.pc = pcAt IDX_procCporsChain2)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs10 : s.getReg s10 = posW0Base pos)
    (ha0 : s.getReg a0 = BitVec.ofNat 64 g)
    (ha2 : s.getReg a2 = lo64 x0)
    (ha3 : s.getReg a3 = hi64 x0)
    (hkp : s.getMem 0x3370#64 = BitVec.ofNat 64 (kCount sorted g))
    (hf : CporsFLoaded sorted s) :
    let kptr := kCount sorted g
    let matched := (sorted.map (· / 2)).any (fun x => decide (x = g))
    ∃ (stA : MachineState) (nA : Nat),
      nA ≤ S_CP_CHAIN2_PRE_MAX ∧
      Steps signImage s nA nA stA ∧
      stA.pc = pcAt IDX_cp2Step0 ∧
      stA.getReg ra = s.getReg ra ∧
      CalleeSavedEq s stA ∧
      stA.getReg a4 = BitVec.ofNat 64 g ∧
      stA.getReg a5 = (if matched then 1#64 else 0#64) ∧
      stA.getReg t6 = (if matched then BitVec.ofNat 64 ((sorted.getD kptr 0) % 2) else 2#64) ∧
      (matched = true → stA.getReg a6 = BitVec.ofNat 64 (0x90 + 16 * kptr)) ∧
      stA.getMem 0x2000#64 = hdrW0 TAG_CP_CHAIN 0 (pos48 pos) ∧
      stA.getMem 0x2010#64 = lo64 x0 ∧ stA.getMem 0x2018#64 = hi64 x0 ∧
      stA.getMem 0x2020#64 = 0#64 ∧ stA.getMem 0x2028#64 = 0#64 ∧
      stA.getMem 0x2030#64 = 0#64 ∧ stA.getMem 0x2038#64 = 0#64 ∧
      stA.getMem 0x3370#64 = BitVec.ofNat 64 (kCount sorted (g + 1)) ∧
      (matched = true → (sorted.getD kptr 0) % 2 = 0 →
        stA.getMem (BitVec.ofNat 64 (0x90 + 16 * kptr)) = lo64 x0 ∧
        stA.getMem (BitVec.ofNat 64 (0x90 + 16 * kptr + 8)) = hi64 x0) ∧
      (∀ a : Word, OutsideCpChain kptr a → stA.getMem a = s.getMem a) := by
  intro kptr matched
  have hk_le : kptr ≤ 9 := by rw [← hlen]; exact kCount_le_len sorted g
  have hblk0 := (pathRun_sound cfgNA signImage (pcAt 445) s 20 (pcAt IDX_procCporsChain2) stGpS11
    blkCpCh2Setup.res blkCpCh2Setup (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt IDX_procCporsChain2) hpc hgp hs11] at hblk0
  set s1 := blkCpCh2Setup.res.toState s
  have hr1 := blkCpCh2Setup_spec s
  have hm1 := blkCpCh2Setup_mem s
  have h1_cs : CalleeSavedEq s s1 :=
    ⟨hr1.2.2.2.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.2.2.2.2.1.trans hgp.symm,
     hr1.2.2.2.2.2.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs11.symm⟩
  have h1_w0 : s1.getMem 0x2000#64 = hdrW0 TAG_CP_CHAIN 0 (pos48 pos) := by
    rw [hm1.1, hs10]; exact posW0Base_or_tag pos TAG_CP_CHAIN
  have h1_t0 : s1.getReg t0 = BitVec.ofNat 64 kptr := hr1.2.2.2.2.2.2.2.1.trans hkp
  have hf445 : fetch signImage s1 = some (.base (.BEQ t0 t1 0x3C#13)) :=
    fetch_sign (i := 445) hr1.1 rfl
  by_cases hk9 : kptr = 9
  · -- Case 1: kptr = 9 (all 9 targets already harvested) -> beq taken -> IDX_cp2Step0
    have ⟨hk_next, hmat⟩ := kCount_step_miss_eq sorted hasc g (by omega)
    have h445 : Steps signImage s1 1 1 (s1.setPC (pcAt IDX_cp2Step0)) :=
      (step_beq_taken hf445 (by rw [h1_t0, hr1.2.2.2.2.2.2.2.2.1, hk9])).of_state_eq (by rw [hr1.1]; rfl)
    have hcyc_eq : blkCpCh2Setup.res.cycles = blkCpCh2Setup.res.steps := rfl
    refine ⟨s1.setPC (pcAt IDX_cp2Step0), blkCpCh2Setup.res.steps + 1,
      by unfold S_CP_CHAIN2_PRE_MAX; omega,
      Steps.of_eq (Steps.trans hblk0 h445) rfl (by omega),
      rfl, hr1.2.1, calleeSaved_trans h1_cs (calleeSaved_setPC _ _),
      hr1.2.2.2.2.1.trans ha0, by rw [getReg_setPC, show s1.getReg a5 = 0#64 from hr1.2.2.2.2.2.1]; simp [matched, hmat],
      by rw [getReg_setPC, show s1.getReg t6 = 2#64 from hr1.2.2.2.2.2.2.1]; simp [matched, hmat],
      fun h => by simp [matched, hmat] at h,
      h1_w0, hm1.2.1.trans ha2, hm1.2.2.1.trans ha3,
      hm1.2.2.2.1, hm1.2.2.2.2.1, hm1.2.2.2.2.2.1, hm1.2.2.2.2.2.2.1,
      by simp only [getMem_setPC]; rw [hm1.2.2.2.2.2.2.2 0x3370#64 (Or.inr (by decide)), hkp, hk_next, hlen]; exact congrArg (BitVec.ofNat 64) hk9,
      fun h _ => by simp [matched, hmat] at h,
      fun a ha => by simp only [getMem_setPC]; exact hm1.2.2.2.2.2.2.2 a ha.2.2.1⟩
  · -- kptr < 9: beq not taken -> 446, run blkCpCh2ChkIdx
    have hk_lt : kptr < 9 := by omega
    have h445 : Steps signImage s1 1 1 (s1.setPC (pcAt 446)) :=
      (step_beq_not_taken hf445 (by
        rw [h1_t0, hr1.2.2.2.2.2.2.2.2.1]; intro h; have := congrArg BitVec.toNat h; simp at this; omega)).of_state_eq
        (by rw [hr1.1]; rfl)
    set s2 := s1.setPC (pcAt 446)
    have h2_t0 : s2.getReg t0 = BitVec.ofNat 64 kptr := h1_t0
    have h2_addr : BinOp.sll.eval (s2.getReg t0) 3#64 + 13184#64 = BitVec.ofNat 64 (0x3380 + 8 * kptr) := by
      rw [h2_t0]
      have : kptr = 0 ∨ kptr = 1 ∨ kptr = 2 ∨ kptr = 3 ∨ kptr = 4 ∨ kptr = 5 ∨ kptr = 6 ∨ kptr = 7 ∨ kptr = 8 := by omega
      rcases this with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    have hblk1 := (pathRun_sound cfgNA signImage (pcAt 450) s2 10 (pcAt 446) stGpS11
      blkCpCh2ChkIdx.res blkCpCh2ChkIdx (by
        simp only [blkCpCh2ChkIdx.res, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq, Oblig.holds, Addr.eval, E.eval]
        rw [show Reg.x5 = t0 from rfl, h2_t0]
        have : kptr = 0 ∨ kptr = 1 ∨ kptr = 2 ∨ kptr = 3 ∨ kptr = 4 ∨ kptr = 5 ∨ kptr = 6 ∨ kptr = 7 ∨ kptr = 8 := by omega
        rcases this with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)).1
    rw [stGpS11_toState_eq s2 (pcAt 446) rfl hr1.2.2.2.2.2.2.2.2.2.2.1 hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hblk1
    set s3 := blkCpCh2ChkIdx.res.toState s2
    have hr3 := blkCpCh2ChkIdx_spec s2
    have h3_fval : s3.getReg t2 = BitVec.ofNat 64 (sorted.getD kptr 0) := by
      rw [hr3.2.2.2.2.2.2.2.2.1, h2_addr]
      simp only [s2, getMem_setPC]
      rw [hm1.2.2.2.2.2.2.2 _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
      exact hf ⟨kptr, hk_lt⟩
    have hf_lt18 : sorted.getD kptr 0 < 2 ^ 18 := by
      have hlt' : kptr < sorted.length := by omega
      have hmem : sorted.getD kptr 0 ∈ sorted := by
        simp only [List.getD, List.getElem?_eq_getElem hlt', Option.getD_some]; exact List.getElem_mem hlt'
      exact hbound _ hmem
    have h3_idx : s3.getReg t3 = BitVec.ofNat 64 ((sorted.getD kptr 0) / 2) := by
      rw [hr3.2.2.2.2.2.2.2.2.2.1, h2_addr]
      have hmem_eq : s2.getMem (BitVec.ofNat 64 (0x3380 + 8 * kptr)) = BitVec.ofNat 64 (sorted.getD kptr 0) := by
        simp only [s2, getMem_setPC]
        rw [hm1.2.2.2.2.2.2.2 _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
        exact hf ⟨kptr, hk_lt⟩
      rw [hmem_eq]; change BitVec.ofNat 64 (sorted.getD kptr 0) >>> 1 = _
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h3_a4 : s3.getReg a4 = BitVec.ofNat 64 g := hr3.2.2.2.2.1.trans (hr1.2.2.2.2.1.trans ha0)
    have h3_cs : CalleeSavedEq s s3 :=
      calleeSaved_trans h1_cs (calleeSaved_trans (calleeSaved_setPC _ _)
        ⟨hr3.2.2.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.1.trans hr1.2.2.2.2.2.2.2.2.2.2.1.symm,
         hr3.2.2.2.2.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm⟩)
    have h3_mem : ∀ a : Word, s3.getMem a = s1.getMem a := hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hf450 : fetch signImage s3 = some (.base (.BNE t3 a4 0x28#13)) :=
      fetch_sign (i := 450) hr3.1 rfl
    have hcyc01 : blkCpCh2Setup.res.cycles = blkCpCh2Setup.res.steps ∧
        blkCpCh2ChkIdx.res.cycles = blkCpCh2ChkIdx.res.steps := ⟨rfl, rfl⟩
    by_cases hhit : (sorted.getD kptr 0) / 2 = g
    · -- Case 2: HIT! bne not taken -> 451, run blkCpCh2Match
      have ⟨hk_next, hmat⟩ := kCount_step_hit sorted hasc g (by omega) hhit
      have h450 : Steps signImage s3 1 1 (s3.setPC (pcAt 451)) :=
        (step_bne_not_taken hf450 (by rw [h3_idx, h3_a4, hhit])).of_state_eq (by rw [hr3.1]; rfl)
      set s4 := s3.setPC (pcAt 451)
      have hblk2 := (pathRun_sound cfgNA signImage (pcAt 457) s4 15 (pcAt 451) stGpS11
        blkCpCh2Match.res blkCpCh2Match (by intro _ h; cases h)).1
      rw [stGpS11_toState_eq s4 (pcAt 451) rfl hr3.2.2.2.2.2.2.2.2.2.2.2.1 hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hblk2
      set s5 := blkCpCh2Match.res.toState s4
      have hr5 := blkCpCh2Match_spec s4
      have hm5 := blkCpCh2Match_mem s4
      have h5_t6 : s5.getReg t6 = BitVec.ofNat 64 ((sorted.getD kptr 0) % 2) := by
        rw [hr5.2.2.2.2.2.2.1]; simp only [s4, getReg_setPC, h3_fval]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : sorted.getD kptr 0 < 2 ^ 64),
          show (1 : Nat) % 2 ^ 64 = 1 by decide, Nat.and_one_is_mod,
          Nat.mod_eq_of_lt (by omega : sorted.getD kptr 0 % 2 < 2 ^ 64)]
      have h3_t0 : s3.getReg t0 = BitVec.ofNat 64 kptr := hr3.2.2.2.2.2.2.1.trans h2_t0
      have h5_a6 : s5.getReg a6 = BitVec.ofNat 64 (0x90 + 16 * kptr) := by
        rw [hr5.2.2.2.2.2.2.2.1]; simp only [s4, getReg_setPC, h3_t0]
        change (BitVec.ofNat 64 kptr <<< 4) + 0x90#64 = _
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
      have h5_kptr : s5.getMem 0x3370#64 = BitVec.ofNat 64 (kCount sorted (g + 1)) := by
        rw [hm5.1, hk_next]; simp only [s4, getReg_setPC, h3_t0]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h5_cs : CalleeSavedEq s s5 :=
        calleeSaved_trans h3_cs (calleeSaved_trans (calleeSaved_setPC _ _)
          ⟨hr5.2.2.2.2.2.2.2.2.1, hr5.2.2.2.2.2.2.2.2.2.1.trans hr3.2.2.2.2.2.2.2.2.2.2.2.1.symm,
           hr5.2.2.2.2.2.2.2.2.2.2.1, hr5.2.2.2.2.2.2.2.2.2.2.2.1,
           hr5.2.2.2.2.2.2.2.2.2.2.2.2.1, hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩)
      have hf457 : fetch signImage s5 = some (.base (.BNE t6 zero 12#13)) :=
        fetch_sign (i := 457) hr5.1 rfl
      have hcyc23 : blkCpCh2Match.res.cycles = blkCpCh2Match.res.steps ∧
          blkCpCh2Harv0.res.cycles = blkCpCh2Harv0.res.steps := ⟨rfl, rfl⟩
      by_cases hh0 : (sorted.getD kptr 0) % 2 = 0
      · -- Subcase 2a: h = 0 -> bne not taken -> 458, run blkCpCh2Harv0 -> IDX_cp2Step0
        have h457 : Steps signImage s5 1 1 (s5.setPC (pcAt 458)) :=
          (step_bne_not_taken hf457 (by rw [h5_t6, hh0, getReg_zero])).of_state_eq (by rw [hr5.1]; rfl)
        set s6 := s5.setPC (pcAt 458)
        have h6_a6 : s6.getReg a6 = BitVec.ofNat 64 (0x90 + 16 * kptr) := h5_a6
        have hblk3 := (pathRun_sound cfgNA signImage (pcAt IDX_cp2Step0) s6 10 (pcAt 458) stGpS11
          blkCpCh2Harv0.res blkCpCh2Harv0 (by
            simp only [blkCpCh2Harv0.res, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, Oblig.holds, Addr.eval, E.eval]
            rw [show Reg.x16 = a6 from rfl, h6_a6]
            have : kptr = 0 ∨ kptr = 1 ∨ kptr = 2 ∨ kptr = 3 ∨ kptr = 4 ∨ kptr = 5 ∨ kptr = 6 ∨ kptr = 7 ∨ kptr = 8 := by omega
            rcases this with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)).1
        rw [stGpS11_toState_eq s6 (pcAt 458) rfl hr5.2.2.2.2.2.2.2.2.2.1 hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hblk3
        set s7 := blkCpCh2Harv0.res.toState s6
        have hr7 := blkCpCh2Harv0_spec s6
        have hm7 := blkCpCh2Harv0_mem s6 kptr hk_lt h6_a6
        have h7_cs : CalleeSavedEq s s7 :=
          calleeSaved_trans h5_cs (calleeSaved_trans (calleeSaved_setPC _ _)
            ⟨hr7.2.2.2.2.2.2.1, hr7.2.2.2.2.2.2.2.1.trans hr5.2.2.2.2.2.2.2.2.2.1.symm,
             hr7.2.2.2.2.2.2.2.2.1, hr7.2.2.2.2.2.2.2.2.2.1,
             hr7.2.2.2.2.2.2.2.2.2.2.1, hr7.2.2.2.2.2.2.2.2.2.2.2.1,
             hr7.2.2.2.2.2.2.2.2.2.2.2.2.1, hr7.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hr7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hr7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hr7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hr7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm⟩)
        have h7_mem_hi : ∀ a : Word, 0x2000 ≤ a.toNat → a ≠ 0x3370#64 → s7.getMem a = s1.getMem a := by
          intro a ha h3370
          rw [hm7.2.2 a (by intro h; subst h; simp [BitVec.toNat_ofNat] at ha; omega)
                (by intro h; subst h; simp [BitVec.toNat_ofNat] at ha; omega)]
          simp only [s6, getMem_setPC]; rw [hm5.2 a h3370]; simp only [s4, getMem_setPC]; exact h3_mem a
        refine ⟨s7, S_CP_CHAIN2_PRE_MAX, le_refl _,
          Steps.of_eq (Steps.trans hblk0 (Steps.trans h445 (Steps.trans hblk1 (Steps.trans h450 (Steps.trans hblk2 (Steps.trans h457 hblk3))))))
            (by unfold S_CP_CHAIN2_PRE_MAX; omega) (by unfold S_CP_CHAIN2_PRE_MAX; omega),
          hr7.1, hr7.2.1.trans (hr5.2.1.trans (hr3.2.1.trans hr1.2.1)), h7_cs,
          hr7.2.2.1.trans (hr5.2.2.2.2.1.trans h3_a4),
          by rw [show s7.getReg a5 = s6.getReg a5 from hr7.2.2.2.1, show s6.getReg a5 = 1#64 from hr5.2.2.2.2.2.1]; simp [matched, hmat],
          by rw [show s7.getReg t6 = s6.getReg t6 from hr7.2.2.2.2.2.1, show s6.getReg t6 = s5.getReg t6 from rfl, h5_t6]; simp [matched, hmat],
          fun _ => hr7.2.2.2.2.1.trans h6_a6,
          (h7_mem_hi 0x2000#64 (by decide) (by decide)).trans h1_w0,
          (h7_mem_hi 0x2010#64 (by decide) (by decide)).trans (hm1.2.1.trans ha2),
          (h7_mem_hi 0x2018#64 (by decide) (by decide)).trans (hm1.2.2.1.trans ha3),
          (h7_mem_hi 0x2020#64 (by decide) (by decide)).trans hm1.2.2.2.1,
          (h7_mem_hi 0x2028#64 (by decide) (by decide)).trans hm1.2.2.2.2.1,
          (h7_mem_hi 0x2030#64 (by decide) (by decide)).trans hm1.2.2.2.2.2.1,
          (h7_mem_hi 0x2038#64 (by decide) (by decide)).trans hm1.2.2.2.2.2.2.1,
          by rw [hm7.2.2 0x3370#64 (by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)
                   (by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)]
             exact h5_kptr,
          fun _ _ => ⟨hm7.1.trans (hr5.2.2.1.trans (hr3.2.2.1.trans (hr1.2.2.1.trans ha2))),
                      hm7.2.1.trans (hr5.2.2.2.1.trans (hr3.2.2.2.1.trans (hr1.2.2.2.1.trans ha3)))⟩,
          fun a ha => by
            rw [hm7.2.2 a ha.1 ha.2.1]; simp only [s6, getMem_setPC]
            rw [hm5.2 a ha.2.2.2.2]; simp only [s4, getMem_setPC]
            rw [h3_mem a]; exact hm1.2.2.2.2.2.2.2 a ha.2.2.1⟩
      · -- Subcase 2b: h = 1 -> bne taken -> IDX_cp2Step0
        have hh1 : (sorted.getD kptr 0) % 2 = 1 := by omega
        have h457 : Steps signImage s5 1 1 (s5.setPC (pcAt IDX_cp2Step0)) :=
          (step_bne_taken hf457 (by rw [h5_t6, hh1, getReg_zero]; decide)).of_state_eq (by rw [hr5.1]; rfl)
        refine ⟨s5.setPC (pcAt IDX_cp2Step0),
          blkCpCh2Setup.res.steps + 1 + blkCpCh2ChkIdx.res.steps + 1 + blkCpCh2Match.res.steps + 1,
          by unfold S_CP_CHAIN2_PRE_MAX; omega,
          Steps.of_eq (Steps.trans hblk0 (Steps.trans h445 (Steps.trans hblk1 (Steps.trans h450 (Steps.trans hblk2 h457)))))
            (by omega) (by omega),
          rfl, hr5.2.1.trans (hr3.2.1.trans hr1.2.1), calleeSaved_trans h5_cs (calleeSaved_setPC _ _),
          hr5.2.2.2.2.1.trans h3_a4,
          by rw [getReg_setPC, show s5.getReg a5 = 1#64 from hr5.2.2.2.2.2.1]; simp [matched, hmat],
          by rw [getReg_setPC, h5_t6]; simp [matched, hmat],
          fun _ => h5_a6,
          by simp only [getMem_setPC]; rw [hm5.2 0x2000#64 (by decide)]; simp only [s4, getMem_setPC]; rw [h3_mem]; exact h1_w0,
          by simp only [getMem_setPC]; rw [hm5.2 0x2010#64 (by decide)]; simp only [s4, getMem_setPC]; rw [h3_mem]; exact hm1.2.1.trans ha2,
          by simp only [getMem_setPC]; rw [hm5.2 0x2018#64 (by decide)]; simp only [s4, getMem_setPC]; rw [h3_mem]; exact hm1.2.2.1.trans ha3,
          by simp only [getMem_setPC]; rw [hm5.2 0x2020#64 (by decide)]; simp only [s4, getMem_setPC]; rw [h3_mem]; exact hm1.2.2.2.1,
          by simp only [getMem_setPC]; rw [hm5.2 0x2028#64 (by decide)]; simp only [s4, getMem_setPC]; rw [h3_mem]; exact hm1.2.2.2.2.1,
          by simp only [getMem_setPC]; rw [hm5.2 0x2030#64 (by decide)]; simp only [s4, getMem_setPC]; rw [h3_mem]; exact hm1.2.2.2.2.2.1,
          by simp only [getMem_setPC]; rw [hm5.2 0x2038#64 (by decide)]; simp only [s4, getMem_setPC]; rw [h3_mem]; exact hm1.2.2.2.2.2.2.1,
          h5_kptr,
          fun _ h0 => absurd h0 hh0,
          fun a ha => by
            simp only [getMem_setPC]; rw [hm5.2 a ha.2.2.2.2]; simp only [s4, getMem_setPC]
            rw [h3_mem a]; exact hm1.2.2.2.2.2.2.2 a ha.2.2.1⟩
    · -- Case 3: MISS (kptr < 9, idx ≠ g) -> bne taken -> IDX_cp2Step0
      have ⟨hk_next, hmat⟩ := kCount_step_miss_ne sorted hasc g (by omega) hhit
      have h450 : Steps signImage s3 1 1 (s3.setPC (pcAt IDX_cp2Step0)) :=
        (step_bne_taken hf450 (by
          rw [h3_idx, h3_a4]; intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
          exact hhit this)).of_state_eq (by rw [hr3.1]; rfl)
      refine ⟨s3.setPC (pcAt IDX_cp2Step0),
        blkCpCh2Setup.res.steps + 1 + blkCpCh2ChkIdx.res.steps + 1,
        by unfold S_CP_CHAIN2_PRE_MAX; omega,
        Steps.of_eq (Steps.trans hblk0 (Steps.trans h445 (Steps.trans hblk1 h450))) (by omega) (by omega),
        rfl, hr3.2.1.trans hr1.2.1, calleeSaved_trans h3_cs (calleeSaved_setPC _ _),
        h3_a4, by rw [getReg_setPC, show s3.getReg a5 = 0#64 from hr3.2.2.2.2.2.1.trans hr1.2.2.2.2.2.1]; simp [matched, hmat],
        by rw [getReg_setPC, show s3.getReg t6 = 2#64 from hr3.2.2.2.2.2.2.2.1.trans hr1.2.2.2.2.2.2.1]; simp [matched, hmat],
        fun h => by simp [matched, hmat] at h,
        by simp only [getMem_setPC]; rw [h3_mem]; exact h1_w0,
        by simp only [getMem_setPC]; rw [h3_mem]; exact hm1.2.1.trans ha2,
        by simp only [getMem_setPC]; rw [h3_mem]; exact hm1.2.2.1.trans ha3,
        by simp only [getMem_setPC]; rw [h3_mem]; exact hm1.2.2.2.1,
        by simp only [getMem_setPC]; rw [h3_mem]; exact hm1.2.2.2.2.1,
        by simp only [getMem_setPC]; rw [h3_mem]; exact hm1.2.2.2.2.2.1,
        by simp only [getMem_setPC]; rw [h3_mem]; exact hm1.2.2.2.2.2.2.1,
        by simp only [getMem_setPC]; rw [h3_mem, hm1.2.2.2.2.2.2.2 0x3370#64 (Or.inr (by decide)), hkp, hk_next],
        fun h _ => by simp [matched, hmat] at h,
        fun a ha => by simp only [getMem_setPC]; rw [h3_mem]; exact hm1.2.2.2.2.2.2.2 a ha.2.2.1⟩

private theorem blkCpCh2Step0Pre_spec (s : MachineState) :
    let st := blkCpCh2Step0Pre.res.toState s
    st.pc = pcAt 465 ∧
    st.getReg ra = s.getReg ra ∧ st.getReg a4 = s.getReg a4 ∧ st.getReg a5 = s.getReg a5 ∧
    st.getReg a6 = s.getReg a6 ∧ st.getReg t6 = s.getReg t6 ∧
    st.getReg a0 = 0x2000#64 ∧ st.getReg a1 = 64#64 ∧ st.getReg a2 = 0x2180#64 ∧ st.getReg t0 = 0#64 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpCh2Step0Pre_mem (s : MachineState) :
    (blkCpCh2Step0Pre.res.toState s).getMem 0x2008#64 = s.getReg a4 ∧
    (∀ a : Word, a ≠ 0x2008#64 → (blkCpCh2Step0Pre.res.toState s).getMem a = s.getMem a) := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Step0Pre.res]; rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Step0Pre.res]; rw [memEval_const_ne _ _ _ _ _ ha]; rfl

private theorem blkCpCh2Step0Post_spec (s : MachineState) :
    let st := blkCpCh2Step0Post.res.toState s
    st.pc = pcAt 471 ∧
    st.getReg ra = s.getReg ra ∧ st.getReg a4 = s.getReg a4 ∧ st.getReg a5 = s.getReg a5 ∧
    st.getReg a6 = s.getReg a6 ∧ st.getReg t6 = s.getReg t6 ∧
    st.getReg t4 = s.getMem 0x2180#64 ∧ st.getReg t5 = s.getMem 0x2188#64 ∧ st.getReg t0 = 1#64 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpCh2Step0Post_mem (s : MachineState) :
    let st := blkCpCh2Step0Post.res.toState s
    st.getMem 0x2010#64 = s.getMem 0x2180#64 ∧
    st.getMem 0x2018#64 = s.getMem 0x2188#64 ∧
    (∀ a : Word, a ≠ 0x2010#64 → a ≠ 0x2018#64 → st.getMem a = s.getMem a) := by
  refine ⟨?_, ?_, fun a h1 h2 => ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Step0Post.res]
    rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Step0Post.res]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Step0Post.res]
    rw [memEval_const_ne _ _ _ _ _ h2, memEval_const_ne _ _ _ _ _ h1]; rfl

private theorem blkCpCh2Harv1_spec (s : MachineState) :
    let st := blkCpCh2Harv1.res.toState s
    st.pc = pcAt IDX_cp2Step1 ∧
    st.getReg ra = s.getReg ra ∧ st.getReg a4 = s.getReg a4 ∧ st.getReg a5 = s.getReg a5 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpCh2Harv1_mem (s : MachineState) (kptr : Nat) (_hk : kptr < 9)
    (ha6 : s.getReg a6 = BitVec.ofNat 64 (0x90 + 16 * kptr)) :
    let st := blkCpCh2Harv1.res.toState s
    st.getMem (BitVec.ofNat 64 (0x90 + 16 * kptr)) = s.getReg t4 ∧
    st.getMem (BitVec.ofNat 64 (0x90 + 16 * kptr + 8)) = s.getReg t5 ∧
    (∀ a : Word, a ≠ BitVec.ofNat 64 (0x90 + 16 * kptr) →
      a ≠ BitVec.ofNat 64 (0x90 + 16 * kptr + 8) → st.getMem a = s.getMem a) := by
  have h0 : s.getReg a6 + 0#64 = BitVec.ofNat 64 (0x90 + 16 * kptr) := by
    rw [ha6]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have h8 : s.getReg a6 + 8#64 = BitVec.ofNat 64 (0x90 + 16 * kptr + 8) := by
    rw [ha6]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Harv1.res]
    rw [memEval_cons_ne _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval]; rw [show Reg.x16 = a6 from rfl, h8]
          simp [BitVec.toNat_ofNat]; omega),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x16 = a6 from rfl, h0])]
    rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Harv1.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x16 = a6 from rfl, h8])]
    rfl
  · intro a hne0 hne8
    rw [Result_toState_getMem]; dsimp only [blkCpCh2Harv1.res]
    rw [memEval_cons_ne _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval]; rw [show Reg.x16 = a6 from rfl, h8]
          exact fun heq => hne8 (BitVec.eq_of_toNat_eq heq)),
        memEval_cons_ne _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval]; rw [show Reg.x16 = a6 from rfl, h0]
          exact fun heq => hne0 (BitVec.eq_of_toNat_eq heq))]
    rfl

private theorem blkCpCh2Step1Pre_spec (s : MachineState) :
    let st := blkCpCh2Step1Pre.res.toState s
    st.pc = pcAt 482 ∧
    st.getReg ra = s.getReg ra ∧ st.getReg a5 = s.getReg a5 ∧
    st.getReg a0 = 0x2000#64 ∧ st.getReg a1 = 64#64 ∧ st.getReg a2 = 0x2180#64 ∧ st.getReg t0 = 0#64 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpCh2Step1Pre_mem (s : MachineState) :
    (blkCpCh2Step1Pre.res.toState s).getMem 0x2008#64 =
      (((1#64 : Word) <<< ((32#64 : Word).toNat % 64)) ||| s.getReg a4) ∧
    (∀ a : Word, a ≠ 0x2008#64 → (blkCpCh2Step1Pre.res.toState s).getMem a = s.getMem a) := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Step1Pre.res]; rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpCh2Step1Pre.res]; rw [memEval_const_ne _ _ _ _ _ ha]; rfl

private theorem blkCpCh2Step1Post_spec (s : MachineState) :
    let st := blkCpCh2Step1Post.res.toState s
    st.pc = pcAt 486 ∧
    st.getReg ra = s.getReg ra ∧
    st.getReg a0 = s.getMem 0x2180#64 ∧
    st.getReg a1 = s.getMem 0x2188#64 ∧
    st.getReg a2 = s.getReg a5 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (∀ a : Word, st.getMem a = s.getMem a) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- Exact refinement of `procCporsChain2` (`idx 432..486`) matching `W3.Spec.cpLeaf` (`2` compressions). -/
theorem exec_cporsChain2 {α : Type} (pos : BitVec 43) (sorted : List Nat)
    (hlen : sorted.length = 9) (hbound : ∀ f ∈ sorted, f < 2 ^ 18)
    (hasc : ascStrict (sorted.map (· / 2)) = true)
    (g : Nat) (hg : g < 2 ^ 17) (x0 : Bytes 16)
    (s : MachineState) (fuel : Nat) (k : Execution → α)
    (cont : (Bytes 16 × (Nat → Bytes 16)) → OracleComp HashSpec α)
    (hfuel : S_CP_CHAIN2_MAX ≤ fuel)
    (hpc : s.pc = pcAt IDX_procCporsChain2)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs10 : s.getReg s10 = posW0Base pos)
    (ha0 : s.getReg a0 = BitVec.ofNat 64 g)
    (ha2 : s.getReg a2 = lo64 x0)
    (ha3 : s.getReg a3 = hi64 x0)
    (hra : (s.getReg ra).toNat % 2 = 0)
    (hkp : s.getMem 0x3370#64 = BitVec.ofNat 64 (kCount sorted g))
    (hf : CporsFLoaded sorted s)
    (hcont : ∀ (x2 : Bytes 16) (ctab : Nat → Bytes 16) (s' : MachineState) (steps cyc : Nat),
      steps ≤ S_CP_CHAIN2_MAX →
      cyc ≤ C_CP_CHAIN2_MAX →
      s'.pc = s.getReg ra →
      s'.getReg a0 = lo64 x2 →
      s'.getReg a1 = hi64 x2 →
      s'.getReg a2 = (if (sorted.map (· / 2)).any (fun x => decide (x = g)) then 1#64 else 0#64) →
      CalleeSavedEq s s' →
      s'.getMem 0x3370#64 = BitVec.ofNat 64 (kCount sorted (g + 1)) →
      ((sorted.map (· / 2)).any (fun x => decide (x = g)) = true →
        let kptr := kCount sorted g
        s'.getMem (BitVec.ofNat 64 (0x90 + 16 * kptr)) = lo64 (ctab ((sorted.getD kptr 0) % 2)) ∧
        s'.getMem (BitVec.ofNat 64 (0x90 + 16 * kptr + 8)) = hi64 (ctab ((sorted.getD kptr 0) % 2))) →
      (∀ a : Word, OutsideCpChain (kCount sorted g) a → s'.getMem a = s.getMem a) →
      (fun r => k (r.charge cyc 2)) <$> Riscv.execute signImage (fuel - steps) s' = cont (x2, ctab)) :
    k <$> Riscv.execute signImage fuel s = cpLeaf pos g x0 >>= cont := by
  set kptr := kCount sorted g
  set matched := (sorted.map (· / 2)).any (fun x => decide (x = g))
  have hk_lt_if : matched = true → kptr < 9 := by
    intro hmat
    have hk_le : kptr ≤ 9 := by rw [← hlen]; exact kCount_le_len sorted g
    by_contra hge
    have hk9 : kptr = sorted.length := by omega
    have := (kCount_step_miss_eq sorted hasc g hk9).2
    simp [matched, this] at hmat
  obtain ⟨stA, nA, hnA, hstepA, hA_pc, hA_ra, hA_cs, hA_a4, hA_a5, hA_t6, hA_a6,
    hA_m0, hA_m2, hA_m3, hA_m4, hA_m5, hA_m6, hA_m7, hA_kptr, hA_harv0, hA_out⟩ :=
    steps_cpCh2Prefix pos sorted hlen hbound hasc g hg x0 s hpc hgp hs11 hs10 ha0 ha2 ha3 hkp hf
  have hA_gp : stA.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := hA_cs.2.1.trans hgp
  have hA_s11 : stA.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
    hA_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs11
  -- Step 0 pre-hash (460 -> 465)
  have hblkS0 := (pathRun_sound cfgNA signImage (pcAt 465) stA 10 (pcAt IDX_cp2Step0) stGpS11
    blkCpCh2Step0Pre.res blkCpCh2Step0Pre (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq stA (pcAt IDX_cp2Step0) hA_pc hA_gp hA_s11] at hblkS0
  set st0 := blkCpCh2Step0Pre.res.toState stA
  have hr0 := blkCpCh2Step0Pre_spec stA
  have hm0 := blkCpCh2Step0Pre_mem stA
  have hstA0 := Steps.trans hstepA hblkS0
  have hfuel0 : fuel = (fuel - (nA + blkCpCh2Step0Pre.res.steps)) + (nA + blkCpCh2Step0Pre.res.steps) := by
    unfold S_CP_CHAIN2_MAX S_CP_CHAIN2_PRE_MAX S_CP_CHAIN2_POST_MAX at hfuel
    unfold S_CP_CHAIN2_PRE_MAX at hnA; omega
  rw [hfuel0, SignHt.map_execute_steps hstA0]
  -- Hash 0: x1 ← hashCpChain pos g 0 x0
  conv_rhs => unfold cpLeaf hashCpChain; simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
  have hv0 : hashArgumentsValid st0 = true := by
    dsimp only [st0]; unfold hashArgumentsValid
    rw [show Reg.x10 = a0 from rfl, show Reg.x11 = a1 from rfl, show Reg.x12 = a2 from rfl,
      hr0.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.2.1]; decide
  have hq0 : hashInput st0 =
      qCpChain (pos48 pos) (addr16 g) (addr16 (g / 2 ^ 16)) (addr16 0) x0 := by
    have h10 : (st0.getReg .x10).toNat % 8 = 0 := by dsimp only [st0]; rw [show Reg.x10 = a0 from rfl, hr0.2.2.2.2.2.2.1]; decide
    rw [hashInput_eq_words st0 0 (by dsimp only [st0]; exact hr0.2.2.2.2.2.2.2.1) (by decide) h10]
    dsimp only [st0]; rw [show Reg.x10 = a0 from rfl, hr0.2.2.2.2.2.2.1]
    have hrw : (blkCpCh2Step0Pre.res.toState stA).readWords 0x2000#64 8 =
        [ hdrW0 TAG_CP_CHAIN 0 (pos48 pos), hdrW1 (addr16 g) (addr16 (g / 2 ^ 16)) (addr16 0) 0,
          lo64 x0, hi64 x0, 0#64, 0#64, 0#64, 0#64 ] := by
      simp only [MachineState.readWords,
        show (0x2000#64 + 8 : Word) = 0x2008#64 by decide,
        show (0x2008#64 + 8 : Word) = 0x2010#64 by decide,
        show (0x2010#64 + 8 : Word) = 0x2018#64 by decide,
        show (0x2018#64 + 8 : Word) = 0x2020#64 by decide,
        show (0x2020#64 + 8 : Word) = 0x2028#64 by decide,
        show (0x2028#64 + 8 : Word) = 0x2030#64 by decide,
        show (0x2030#64 + 8 : Word) = 0x2038#64 by decide]
      rw [hm0.2 0x2000#64 (by decide), hA_m0, hm0.1, hA_a4, hdrW1_cpChain_step0 g hg,
        hm0.2 0x2010#64 (by decide), hA_m2, hm0.2 0x2018#64 (by decide), hA_m3,
        hm0.2 0x2020#64 (by decide), hA_m4, hm0.2 0x2028#64 (by decide), hA_m5,
        hm0.2 0x2030#64 (by decide), hA_m6, hm0.2 0x2038#64 (by decide), hA_m7]
    rw [hrw]; exact queryOfWords_qCpChain ..
  have hf465 : fetch signImage st0 = some (.base .ECALL) := fetch_sign (i := 465) hr0.1 rfl
  let fuel_h0 := fuel - (nA + blkCpCh2Step0Pre.res.steps) - 1
  rw [show fuel - (nA + blkCpCh2Step0Pre.res.steps) = fuel_h0 + 1 by
    dsimp only [fuel_h0]; unfold S_CP_CHAIN2_MAX S_CP_CHAIN2_PRE_MAX S_CP_CHAIN2_POST_MAX at hfuel
    unfold S_CP_CHAIN2_PRE_MAX at hnA; omega]
  rw [SignHt.map_execute_hash fuel_h0 hf465 hr0.2.2.2.2.2.2.2.2.2.1 hv0, hq0, blocks_qCpChain, Nat.mul_one]
  refine bind_congr fun raw1 => ?_
  set x1 := trunc128 raw1
  set st1 := writeHash st0 raw1
  have hwh1 := SignHt.getMem_writeHash_2180 st0 raw1 hr0.2.2.2.2.2.2.2.2.1
  have h1_w0 : st1.getMem 0x2000#64 = hdrW0 TAG_CP_CHAIN 0 (pos48 pos) := by
    rw [SignHt.getMem_writeHash_2180_frame st0 raw1 0x2000#64 hr0.2.2.2.2.2.2.2.2.1 (Or.inl (by decide)),
        hm0.2 0x2000#64 (by decide)]; exact hA_m0
  have h1_m4 : st1.getMem 0x2020#64 = 0#64 := by
    rw [SignHt.getMem_writeHash_2180_frame st0 raw1 0x2020#64 hr0.2.2.2.2.2.2.2.2.1 (Or.inl (by decide)),
        hm0.2 0x2020#64 (by decide)]; exact hA_m4
  have h1_m5 : st1.getMem 0x2028#64 = 0#64 := by
    rw [SignHt.getMem_writeHash_2180_frame st0 raw1 0x2028#64 hr0.2.2.2.2.2.2.2.2.1 (Or.inl (by decide)),
        hm0.2 0x2028#64 (by decide)]; exact hA_m5
  have h1_m6 : st1.getMem 0x2030#64 = 0#64 := by
    rw [SignHt.getMem_writeHash_2180_frame st0 raw1 0x2030#64 hr0.2.2.2.2.2.2.2.2.1 (Or.inl (by decide)),
        hm0.2 0x2030#64 (by decide)]; exact hA_m6
  have h1_m7 : st1.getMem 0x2038#64 = 0#64 := by
    rw [SignHt.getMem_writeHash_2180_frame st0 raw1 0x2038#64 hr0.2.2.2.2.2.2.2.2.1 (Or.inl (by decide)),
        hm0.2 0x2038#64 (by decide)]; exact hA_m7
  have h1_x1lo : st1.getMem 0x2180#64 = lo64 x1 := hwh1.1.trans (lo64_trunc128 raw1).symm
  have h1_x1hi : st1.getMem 0x2188#64 = hi64 x1 := hwh1.2.1.trans (hi64_trunc128 raw1).symm
  -- Step 0 post-hash (466 -> 471)
  have hblkP0 := (pathRun_sound cfgNA signImage (pcAt 471) st1 10 (pcAt 466) stGpS11
    blkCpCh2Step0Post.res blkCpCh2Step0Post (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st1 (pcAt 466)
    (by rw [show st1 = writeHash st0 raw1 from rfl, pc_writeHash, hr0.1]; rfl)
    (by rw [show st1 = writeHash st0 raw1 from rfl, getReg_writeHash]; exact hr0.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [show st1 = writeHash st0 raw1 from rfl, getReg_writeHash]; exact hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)] at hblkP0
  set st2 := blkCpCh2Step0Post.res.toState st1
  have hr2 := blkCpCh2Step0Post_spec st1
  have hm2 := blkCpCh2Step0Post_mem st1
  have h2_t6 : st2.getReg t6 = (if matched then BitVec.ofNat 64 ((sorted.getD kptr 0) % 2) else 2#64) := by
    rw [hr2.2.2.2.2.2.1, show st1 = writeHash st0 raw1 from rfl, getReg_writeHash, hr0.2.2.2.2.2.1, hA_t6]
  -- Conditional harvest of x1 (471 -> 474)
  have hharv1 : ∃ (st3 : MachineState) (n3 : Nat),
      n3 ≤ 1 + blkCpCh2Harv1.res.steps ∧
      Steps signImage st2 n3 n3 st3 ∧
      st3.pc = pcAt IDX_cp2Step1 ∧
      st3.getReg ra = s.getReg ra ∧
      st3.getReg a4 = BitVec.ofNat 64 g ∧
      st3.getReg a5 = (if matched then 1#64 else 0#64) ∧
      CalleeSavedEq s st3 ∧
      st3.getMem 0x2000#64 = hdrW0 TAG_CP_CHAIN 0 (pos48 pos) ∧
      st3.getMem 0x2010#64 = lo64 x1 ∧ st3.getMem 0x2018#64 = hi64 x1 ∧
      st3.getMem 0x2020#64 = 0#64 ∧ st3.getMem 0x2028#64 = 0#64 ∧
      st3.getMem 0x2030#64 = 0#64 ∧ st3.getMem 0x2038#64 = 0#64 ∧
      st3.getMem 0x3370#64 = BitVec.ofNat 64 (kCount sorted (g + 1)) ∧
      (matched = true →
        st3.getMem (BitVec.ofNat 64 (0x90 + 16 * kptr)) = lo64 (if (sorted.getD kptr 0) % 2 = 0 then x0 else x1) ∧
        st3.getMem (BitVec.ofNat 64 (0x90 + 16 * kptr + 8)) = hi64 (if (sorted.getD kptr 0) % 2 = 0 then x0 else x1)) ∧
      (∀ a : Word, OutsideCpChain kptr a → st3.getMem a = s.getMem a) := by
    have hst2_cs : CalleeSavedEq s st2 := by
      have h0_cs : CalleeSavedEq stA st0 :=
        ⟨hr0.2.2.2.2.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.2.2.2.2.1.trans hA_gp.symm,
         hr0.2.2.2.2.2.2.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hA_s11.symm⟩
      have h1_cs' : CalleeSavedEq st0 st1 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          exact getReg_writeHash st0 raw1 _
      have h2_cs' : CalleeSavedEq st1 st2 :=
        ⟨hr2.2.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [show st1 = writeHash st0 raw1 from rfl, getReg_writeHash]; exact hr0.2.2.2.2.2.2.2.2.2.2.2.1.symm),
         hr2.2.2.2.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (by rw [show st1 = writeHash st0 raw1 from rfl, getReg_writeHash]; exact hr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm)⟩
      exact calleeSaved_trans hA_cs (calleeSaved_trans h0_cs (calleeSaved_trans h1_cs' h2_cs'))
    have h2_mem_out : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) → (a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) →
        st2.getMem a = stA.getMem a := by
      intro a ha1 ha2
      rw [hm2.2.2 a (by intro h; subst h; simp at ha1) (by intro h; subst h; simp at ha1)]
      rw [SignHt.getMem_writeHash_2180_frame st0 raw1 a hr0.2.2.2.2.2.2.2.2.1 ha2,
          hm0.2 a (by intro h; subst h; simp at ha1)]
    have hf471 : fetch signImage st2 = some (.base (.BNE t6 t0 12#13)) := fetch_sign (i := 471) hr2.1 rfl
    have h2_ra : st2.getReg ra = s.getReg ra := by
      rw [hr2.2.1, show st1 = writeHash st0 raw1 from rfl, getReg_writeHash]; exact hr0.2.1.trans hA_ra
    have h2_a4 : st2.getReg a4 = BitVec.ofNat 64 g := by
      rw [hr2.2.2.1, show st1 = writeHash st0 raw1 from rfl, getReg_writeHash]; exact hr0.2.2.1.trans hA_a4
    have h2_a5 : st2.getReg a5 = (if matched then 1#64 else 0#64) := by
      rw [hr2.2.2.2.1, show st1 = writeHash st0 raw1 from rfl, getReg_writeHash]; exact hr0.2.2.2.1.trans hA_a5
    by_cases hharv1_cond : matched = true ∧ (sorted.getD kptr 0) % 2 = 1
    · rcases hharv1_cond with ⟨hmat, hh1⟩
      have hk_lt : kptr < 9 := hk_lt_if hmat
      have h471 : Steps signImage st2 1 1 (st2.setPC (pcAt 472)) :=
        (step_bne_not_taken hf471 (by rw [h2_t6, hmat, hh1, hr2.2.2.2.2.2.2.2.2.1]; rfl)).of_state_eq
          (by rw [hr2.1]; rfl)
      set st2b := st2.setPC (pcAt 472)
      have h2b_a6 : st2b.getReg a6 = BitVec.ofNat 64 (0x90 + 16 * kptr) := by
        rw [show st2b.getReg a6 = st2.getReg a6 from rfl, hr2.2.2.2.2.1,
            show st1 = writeHash st0 raw1 from rfl, getReg_writeHash, hr0.2.2.2.2.1, hA_a6 hmat]
      have hblkH1 := (pathRun_sound cfgNA signImage (pcAt IDX_cp2Step1) st2b 10 (pcAt 472) stGpS11
        blkCpCh2Harv1.res blkCpCh2Harv1 (by
          simp only [blkCpCh2Harv1.res, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, Oblig.holds, Addr.eval, E.eval]
          rw [show Reg.x16 = a6 from rfl, h2b_a6]
          have : kptr = 0 ∨ kptr = 1 ∨ kptr = 2 ∨ kptr = 3 ∨ kptr = 4 ∨ kptr = 5 ∨ kptr = 6 ∨ kptr = 7 ∨ kptr = 8 := by omega
          rcases this with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)).1
      rw [stGpS11_toState_eq st2b (pcAt 472) rfl hr2.2.2.2.2.2.2.2.2.2.2.1 hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hblkH1
      set st3 := blkCpCh2Harv1.res.toState st2b
      have hr3 := blkCpCh2Harv1_spec st2b
      have hm3 := blkCpCh2Harv1_mem st2b kptr hk_lt h2b_a6
      have h3_hi : ∀ a : Word, 0x2000 ≤ a.toNat → st3.getMem a = st2.getMem a := fun a ha =>
        hm3.2.2 a (by intro h; subst h; simp [BitVec.toNat_ofNat] at ha; omega)
          (by intro h; subst h; simp [BitVec.toNat_ofNat] at ha; omega)
      have h3_cs : CalleeSavedEq s st3 :=
        calleeSaved_trans hst2_cs (calleeSaved_trans (calleeSaved_setPC _ _)
          ⟨hr3.2.2.2.2.1, hr3.2.2.2.2.2.1.trans hr2.2.2.2.2.2.2.2.2.2.2.1.symm,
           hr3.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.1,
           hr3.2.2.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm⟩)
      have hcycH1 : blkCpCh2Harv1.res.cycles = blkCpCh2Harv1.res.steps := rfl
      refine ⟨st3, 1 + blkCpCh2Harv1.res.steps, le_refl _,
        Steps.of_eq (Steps.trans h471 hblkH1) rfl (by omega),
        hr3.1, hr3.2.1.trans h2_ra, hr3.2.2.1.trans h2_a4, hr3.2.2.2.1.trans h2_a5, h3_cs,
        (h3_hi 0x2000#64 (by decide)).trans ((hm2.2.2 0x2000#64 (by decide) (by decide)).trans h1_w0),
        (h3_hi 0x2010#64 (by decide)).trans (hm2.1.trans h1_x1lo),
        (h3_hi 0x2018#64 (by decide)).trans (hm2.2.1.trans h1_x1hi),
        (h3_hi 0x2020#64 (by decide)).trans ((hm2.2.2 0x2020#64 (by decide) (by decide)).trans h1_m4),
        (h3_hi 0x2028#64 (by decide)).trans ((hm2.2.2 0x2028#64 (by decide) (by decide)).trans h1_m5),
        (h3_hi 0x2030#64 (by decide)).trans ((hm2.2.2 0x2030#64 (by decide) (by decide)).trans h1_m6),
        (h3_hi 0x2038#64 (by decide)).trans ((hm2.2.2 0x2038#64 (by decide) (by decide)).trans h1_m7),
        (h3_hi 0x3370#64 (by decide)).trans ((h2_mem_out 0x3370#64 (Or.inr (by decide)) (Or.inr (by decide))).trans hA_kptr),
        fun _ => by simp only [hh1, show (1 : Nat) ≠ 0 by decide, ite_false]; exact ⟨hm3.1.trans (hr2.2.2.2.2.2.2.1.trans h1_x1lo), hm3.2.1.trans (hr2.2.2.2.2.2.2.2.1.trans h1_x1hi)⟩,
        fun a ha => (hm3.2.2 a ha.1 ha.2.1).trans ((h2_mem_out a ha.2.2.1 ha.2.2.2.1).trans (hA_out a ha))⟩
    · -- Skip Harv1 -> bne taken -> IDX_cp2Step1
      have hne : st2.getReg t6 ≠ st2.getReg t0 := by
        rw [h2_t6, hr2.2.2.2.2.2.2.2.2.1]
        by_cases hmat : matched = true
        · have hne1 : (sorted.getD kptr 0) % 2 ≠ 1 := fun h => hharv1_cond ⟨hmat, h⟩
          have hh0 : (sorted.getD kptr 0) % 2 = 0 := by omega
          simp only [hmat, hh0, ite_true]; decide
        · rw [if_neg hmat]; decide
      have h471 : Steps signImage st2 1 1 (st2.setPC (pcAt IDX_cp2Step1)) :=
        (step_bne_taken hf471 hne).of_state_eq (by rw [hr2.1]; rfl)
      refine ⟨st2.setPC (pcAt IDX_cp2Step1), 1, by omega, h471,
        rfl, h2_ra, h2_a4, h2_a5, calleeSaved_trans hst2_cs (calleeSaved_setPC _ _),
        (hm2.2.2 0x2000#64 (by decide) (by decide)).trans h1_w0,
        hm2.1.trans h1_x1lo, hm2.2.1.trans h1_x1hi,
        (hm2.2.2 0x2020#64 (by decide) (by decide)).trans h1_m4,
        (hm2.2.2 0x2028#64 (by decide) (by decide)).trans h1_m5,
        (hm2.2.2 0x2030#64 (by decide) (by decide)).trans h1_m6,
        (hm2.2.2 0x2038#64 (by decide) (by decide)).trans h1_m7,
        (h2_mem_out 0x3370#64 (Or.inr (by decide)) (Or.inr (by decide))).trans hA_kptr,
        fun hmat => by
          have hk_lt : kptr < 9 := hk_lt_if hmat
          have hne1 : (sorted.getD kptr 0) % 2 ≠ 1 := fun h => hharv1_cond ⟨hmat, h⟩
          have hh0 : (sorted.getD kptr 0) % 2 = 0 := by omega
          simp only [hh0, ite_true]
          have hlo_lt : (BitVec.ofNat 64 (0x90 + 16 * kptr)).toNat < 0x2000 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          have hhi_lt : (BitVec.ofNat 64 (0x90 + 16 * kptr + 8)).toNat < 0x2000 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          exact ⟨(h2_mem_out _ (Or.inl hlo_lt) (Or.inl (by omega))).trans (hA_harv0 hmat hh0).1,
                 (h2_mem_out _ (Or.inl hhi_lt) (Or.inl (by omega))).trans (hA_harv0 hmat hh0).2⟩,
        fun a ha => (h2_mem_out a ha.2.2.1 ha.2.2.2.1).trans (hA_out a ha)⟩
  rcases hharv1 with ⟨st3, n3, hn3, hstep3, h3_pc, h3_ra, h3_a4, h3_a5, h3_cs,
    h3_w0, h3_m2, h3_m3, h3_m4, h3_m5, h3_m6, h3_m7, h3_kptr, h3_harv, h3_out⟩
  -- Step 1 pre-hash (474 -> 482)
  have hblkS1 := (pathRun_sound cfgNA signImage (pcAt 482) st3 15 (pcAt IDX_cp2Step1) stGpS11
    blkCpCh2Step1Pre.res blkCpCh2Step1Pre (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st3 (pcAt IDX_cp2Step1) h3_pc (h3_cs.2.1.trans hgp)
    (h3_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs11)] at hblkS1
  set st4 := blkCpCh2Step1Pre.res.toState st3
  have hr4 := blkCpCh2Step1Pre_spec st3
  have hm4 := blkCpCh2Step1Pre_mem st3
  have hstep14 : Steps signImage st1 (blkCpCh2Step0Post.res.steps + n3 + blkCpCh2Step1Pre.res.steps)
      (blkCpCh2Step0Post.res.cycles + n3 + blkCpCh2Step1Pre.res.cycles) st4 :=
    Steps.of_eq (Steps.trans hblkP0 (Steps.trans hstep3 hblkS1)) (by omega) (by omega)
  have hfuel14 : fuel_h0 = (fuel_h0 - (blkCpCh2Step0Post.res.steps + n3 + blkCpCh2Step1Pre.res.steps)) +
      (blkCpCh2Step0Post.res.steps + n3 + blkCpCh2Step1Pre.res.steps) := by
    dsimp only [fuel_h0]; unfold S_CP_CHAIN2_MAX S_CP_CHAIN2_PRE_MAX S_CP_CHAIN2_POST_MAX at hfuel
    unfold S_CP_CHAIN2_PRE_MAX at hnA; omega
  rw [hfuel14, SignHt.map_execute_steps hstep14]
  -- Hash 1: x2 ← hashCpChain pos g 1 x1
  have hv1 : hashArgumentsValid st4 = true := by
    dsimp only [st4]; unfold hashArgumentsValid
    rw [show Reg.x10 = a0 from rfl, show Reg.x11 = a1 from rfl, show Reg.x12 = a2 from rfl,
      hr4.2.2.2.1, hr4.2.2.2.2.1, hr4.2.2.2.2.2.1]; decide
  have hq1 : hashInput st4 =
      qCpChain (pos48 pos) (addr16 g) (addr16 (g / 2 ^ 16)) (addr16 1) x1 := by
    have h10 : (st4.getReg .x10).toNat % 8 = 0 := by dsimp only [st4]; rw [show Reg.x10 = a0 from rfl, hr4.2.2.2.1]; decide
    rw [hashInput_eq_words st4 0 (by dsimp only [st4]; exact hr4.2.2.2.2.1) (by decide) h10]
    dsimp only [st4]; rw [show Reg.x10 = a0 from rfl, hr4.2.2.2.1]
    have hrw : (blkCpCh2Step1Pre.res.toState st3).readWords 0x2000#64 8 =
        [ hdrW0 TAG_CP_CHAIN 0 (pos48 pos), hdrW1 (addr16 g) (addr16 (g / 2 ^ 16)) (addr16 1) 0,
          lo64 x1, hi64 x1, 0#64, 0#64, 0#64, 0#64 ] := by
      simp only [MachineState.readWords,
        show (0x2000#64 + 8 : Word) = 0x2008#64 by decide,
        show (0x2008#64 + 8 : Word) = 0x2010#64 by decide,
        show (0x2010#64 + 8 : Word) = 0x2018#64 by decide,
        show (0x2018#64 + 8 : Word) = 0x2020#64 by decide,
        show (0x2020#64 + 8 : Word) = 0x2028#64 by decide,
        show (0x2028#64 + 8 : Word) = 0x2030#64 by decide,
        show (0x2030#64 + 8 : Word) = 0x2038#64 by decide]
      rw [hm4.2 0x2000#64 (by decide), h3_w0, hm4.1, h3_a4, hdrW1_cpChain_step1 g hg,
        hm4.2 0x2010#64 (by decide), h3_m2, hm4.2 0x2018#64 (by decide), h3_m3,
        hm4.2 0x2020#64 (by decide), h3_m4, hm4.2 0x2028#64 (by decide), h3_m5,
        hm4.2 0x2030#64 (by decide), h3_m6, hm4.2 0x2038#64 (by decide), h3_m7]
    rw [hrw]; exact queryOfWords_qCpChain ..
  have hf482 : fetch signImage st4 = some (.base .ECALL) := fetch_sign (i := 482) hr4.1 rfl
  let fuel_h1 := fuel_h0 - (blkCpCh2Step0Post.res.steps + n3 + blkCpCh2Step1Pre.res.steps) - 1
  rw [show fuel_h0 - (blkCpCh2Step0Post.res.steps + n3 + blkCpCh2Step1Pre.res.steps) = fuel_h1 + 1 by
    dsimp only [fuel_h1, fuel_h0]; unfold S_CP_CHAIN2_MAX S_CP_CHAIN2_PRE_MAX S_CP_CHAIN2_POST_MAX at hfuel
    unfold S_CP_CHAIN2_PRE_MAX at hnA; omega]
  rw [SignHt.map_execute_hash fuel_h1 hf482 hr4.2.2.2.2.2.2.1 hv1, hq1, blocks_qCpChain, Nat.mul_one]
  refine bind_congr fun raw2 => ?_
  set x2 := trunc128 raw2
  set st5 := writeHash st4 raw2
  have hwh2 := SignHt.getMem_writeHash_2180 st4 raw2 hr4.2.2.2.2.2.1
  -- Step 1 post-hash + ret (483 -> 486 -> ra)
  have hblkP1 := (pathRun_sound cfgNA signImage (pcAt 486) st5 10 (pcAt 483) stGpS11
    blkCpCh2Step1Post.res blkCpCh2Step1Post (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st5 (pcAt 483)
    (by rw [show st5 = writeHash st4 raw2 from rfl, pc_writeHash, hr4.1]; rfl)
    (by rw [show st5 = writeHash st4 raw2 from rfl, getReg_writeHash]; exact hr4.2.2.2.2.2.2.2.2.1)
    (by rw [show st5 = writeHash st4 raw2 from rfl, getReg_writeHash]; exact hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)] at hblkP1
  set st6 := blkCpCh2Step1Post.res.toState st5
  have hr6 := blkCpCh2Step1Post_spec st5
  have h6_ra : st6.getReg ra = s.getReg ra := by
    rw [hr6.2.1, show st5 = writeHash st4 raw2 from rfl, getReg_writeHash]; exact hr4.2.1.trans h3_ra
  have hf486 : fetch signImage st6 = some (.base (.JALR zero ra 0#12)) := fetch_sign (i := 486) hr6.1 rfl
  have h486 : Steps signImage st6 1 1 (st6.setPC (s.getReg ra)) :=
    (step_jalr hf486).of_state_eq (by rw [setReg_zero, h6_ra, mask_even_ra _ hra])
  have hstep57 := Steps.trans hblkP1 h486
  set stEnd := st6.setPC (s.getReg ra)
  let totalSteps := nA + blkCpCh2Step0Pre.res.steps + 1 +
    blkCpCh2Step0Post.res.steps + n3 + blkCpCh2Step1Pre.res.steps + 1 +
    blkCpCh2Step1Post.res.steps + 1
  let totalCyc := nA + blkCpCh2Step0Pre.res.cycles + ORACLE_QUERY_RISCV_CYCLES +
    blkCpCh2Step0Post.res.cycles + n3 + blkCpCh2Step1Pre.res.cycles + ORACLE_QUERY_RISCV_CYCLES +
    blkCpCh2Step1Post.res.cycles + 1
  rw [show fuel_h1 = (fuel - totalSteps) + (blkCpCh2Step1Post.res.steps + 1) by
    dsimp only [totalSteps, fuel_h1, fuel_h0]
    unfold S_CP_CHAIN2_MAX S_CP_CHAIN2_PRE_MAX S_CP_CHAIN2_POST_MAX at hfuel
    unfold S_CP_CHAIN2_PRE_MAX at hnA; omega]
  rw [SignHt.map_execute_steps hstep57]
  have hch : (fun r : Execution => k (((((r.charge (blkCpCh2Step1Post.res.cycles + 1) 0).charge
      ORACLE_QUERY_RISCV_CYCLES 1).charge
      (blkCpCh2Step0Post.res.cycles + n3 + blkCpCh2Step1Pre.res.cycles) 0).charge
      ORACLE_QUERY_RISCV_CYCLES 1).charge (nA + blkCpCh2Step0Pre.res.cycles) 0)) =
      (fun r : Execution => k (r.charge totalCyc 2)) := by
    funext r; congr 1; simp only [Execution.charge, totalCyc]; congr 1 <;> omega
  rw [hch]
  have hEnd_mem : ∀ a : Word, a ≠ 0x2008#64 → (a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) →
      stEnd.getMem a = st3.getMem a := by
    intro a hne ha2
    rw [show stEnd.getMem a = st6.getMem a from rfl, hr6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a,
        SignHt.getMem_writeHash_2180_frame st4 raw2 a hr4.2.2.2.2.2.1 ha2, hm4.2 a hne]
  have hEnd_cs : CalleeSavedEq s stEnd := by
    have h4_cs : CalleeSavedEq st3 st4 :=
      ⟨hr4.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.1.trans (h3_cs.2.1.trans hgp).symm,
       hr4.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.1,
       hr4.2.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (h3_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs11).symm⟩
    have h5_cs : CalleeSavedEq st4 st5 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact getReg_writeHash st4 raw2 _
    have h6_cs : CalleeSavedEq st5 st6 :=
      ⟨hr6.2.2.2.2.2.1, hr6.2.2.2.2.2.2.1.trans (by rw [show st5 = writeHash st4 raw2 from rfl, getReg_writeHash]; exact hr4.2.2.2.2.2.2.2.2.1.symm),
       hr6.2.2.2.2.2.2.2.1, hr6.2.2.2.2.2.2.2.2.1, hr6.2.2.2.2.2.2.2.2.2.1, hr6.2.2.2.2.2.2.2.2.2.2.1,
       hr6.2.2.2.2.2.2.2.2.2.2.2.1, hr6.2.2.2.2.2.2.2.2.2.2.2.2.1, hr6.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hr6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hr6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hr6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [show st5 = writeHash st4 raw2 from rfl, getReg_writeHash]; exact hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm)⟩
    exact calleeSaved_trans h3_cs (calleeSaved_trans h4_cs (calleeSaved_trans h5_cs (calleeSaved_trans h6_cs (calleeSaved_setPC _ _))))
  exact hcont x2 (fun h => if h = 0 then x0 else x1) stEnd totalSteps totalCyc
    (by dsimp only [totalSteps]; unfold S_CP_CHAIN2_MAX S_CP_CHAIN2_POST_MAX; omega)
    (by dsimp only [totalCyc]; unfold C_CP_CHAIN2_MAX C_CP_CHAIN2_POST_MAX
        have hcycH1 : blkCpCh2Harv1.res.cycles = blkCpCh2Harv1.res.steps := rfl; omega)
    rfl
    (by rw [show stEnd.getReg a0 = st6.getReg a0 from rfl, hr6.2.2.1]; exact hwh2.1.trans (lo64_trunc128 raw2).symm)
    (by rw [show stEnd.getReg a1 = st6.getReg a1 from rfl, hr6.2.2.2.1]; exact hwh2.2.1.trans (hi64_trunc128 raw2).symm)
    (by rw [show stEnd.getReg a2 = st6.getReg a2 from rfl, hr6.2.2.2.2.1, show st5 = writeHash st4 raw2 from rfl, getReg_writeHash, hr4.2.2.1, h3_a5])
    hEnd_cs
    ((hEnd_mem 0x3370#64 (by decide) (Or.inr (by decide))).trans h3_kptr)
    (fun hmat => by
      have hk_lt : kptr < 9 := hk_lt_if hmat
      have hlo_ne : BitVec.ofNat 64 (0x90 + 16 * kptr) ≠ 0x2008#64 := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hhi_ne : BitVec.ofNat 64 (0x90 + 16 * kptr + 8) ≠ 0x2008#64 := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hlo_lt : (BitVec.ofNat 64 (0x90 + 16 * kptr)).toNat < 0x2180 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hhi_lt : (BitVec.ofNat 64 (0x90 + 16 * kptr + 8)).toNat < 0x2180 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      exact ⟨(hEnd_mem _ hlo_ne (Or.inl hlo_lt)).trans (h3_harv hmat).1,
             (hEnd_mem _ hhi_ne (Or.inl hhi_lt)).trans (h3_harv hmat).2⟩)
    (fun a ha => (hEnd_mem a (by intro h; subst h; rcases ha.2.2.1 with h' | h' <;> simp at h') ha.2.2.2.1).trans (h3_out a ha))

/-! ### 4. `procCporsTree` (`idx 284..431`) exact refinement to `W3.Spec.cpTree` -/

def S_CP_BASE_MAX : Nat :=
  1 + blkCpBasePrf.res.steps + 1 + blkCpBaseCall0.res.steps + S_CP_CHAIN2_MAX +
  blkCpBaseCall1.res.steps + S_CP_CHAIN2_MAX + 1 +
  blkCpBaseHarvPrep.res.steps + 1 + blkCpBasePickL.res.steps +
  blkCpBasePreHash.res.steps + 1 + blkCpBasePostHash.res.steps + 1

def C_CP_BASE_MAX : Nat :=
  1 + blkCpBasePrf.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkCpBaseCall0.res.cycles + C_CP_CHAIN2_MAX +
  blkCpBaseCall1.res.cycles + C_CP_CHAIN2_MAX + 1 +
  blkCpBaseHarvPrep.res.cycles + 1 + blkCpBasePickL.res.cycles +
  blkCpBasePreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkCpBasePostHash.res.cycles + 1

def S_CP_REC_OVERHEAD : Nat :=
  1 + blkCpRecEnter.res.steps + blkCpRecMid.res.steps + 1 +
  blkCpRecHarvPrep.res.steps + 1 + blkCpRecPickL.res.steps +
  blkCpRecPreHash.res.steps + 1 + blkCpRecPostHash.res.steps + 1

def C_CP_REC_OVERHEAD : Nat :=
  1 + blkCpRecEnter.res.cycles + blkCpRecMid.res.cycles + 1 +
  blkCpRecHarvPrep.res.cycles + 1 + blkCpRecPickL.res.cycles +
  blkCpRecPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkCpRecPostHash.res.cycles + 1

def S_CP_TREE_MAX : Nat → Nat
  | 0 => S_CP_BASE_MAX
  | t + 1 => 2 * S_CP_TREE_MAX t + S_CP_REC_OVERHEAD

def C_CP_TREE_MAX : Nat → Nat
  | 0 => C_CP_BASE_MAX
  | t + 1 => 2 * C_CP_TREE_MAX t + C_CP_REC_OVERHEAD

def cpTreeCompressions : Nat → Nat
  | 0 => 6
  | t + 1 => 2 * cpTreeCompressions t + 1

theorem cpTreeCompressions_16 : cpTreeCompressions 16 = CP_SIGN_COMPRESSIONS := rfl

theorem blkCpBasePick_sc :
    blkCpBasePickR.res.steps ≤ blkCpBasePickL.res.steps ∧
    blkCpBasePickR.res.cycles ≤ blkCpBasePickL.res.cycles ∧
    blkCpBaseHarvPrep.res.cycles = blkCpBaseHarvPrep.res.steps ∧
    blkCpBasePickL.res.cycles = blkCpBasePickL.res.steps ∧
    blkCpBasePickR.res.cycles = blkCpBasePickR.res.steps ∧
    blkCpRecPickR.res.steps ≤ blkCpRecPickL.res.steps ∧
    blkCpRecPickR.res.cycles ≤ blkCpRecPickL.res.cycles ∧
    blkCpRecHarvPrep.res.cycles = blkCpRecHarvPrep.res.steps ∧
    blkCpRecPickL.res.cycles = blkCpRecPickL.res.steps ∧
    blkCpRecPickR.res.cycles = blkCpRecPickR.res.steps := by
  decide

theorem sp_off_add (spVal : Word) (off : Nat)
    (hlo : 0xF00000 ≤ spVal.toNat) (hhi : spVal.toNat + off + 8 ≤ MEMORY_BYTES)
    (hal : spVal.toNat % 8 = 0) (hoff : off % 8 = 0) :
    (spVal + BitVec.ofNat 64 off).toNat = spVal.toNat + off ∧
    accessValid (spVal + BitVec.ofNat 64 off) 8 = true := by
  have hlt : spVal.toNat + off < 2 ^ 64 := by unfold MEMORY_BYTES at hhi; omega
  have hnat : (spVal + BitVec.ofNat 64 off).toNat = spVal.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt hlt]
  refine ⟨hnat, accessValid_8_of_bounds (by rw [hnat]; omega) (by rw [hnat]; omega)⟩

theorem octLvl_append_update (lvlNodes : Nat → List (Bytes 16)) (l0 : Fin 17)
    (v : Bytes 16) (s s' : MachineState)
    (hlvl : OctLvlLoaded lvlNodes s)
    (hcap : (lvlNodes l0.val).length < 16)
    (hcnt : s'.getMem (BitVec.ofNat 64 (0x3500 + 8 * l0.val)) =
      BitVec.ofNat 64 ((lvlNodes l0.val).length + 1))
    (hlo : s'.getMem (BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * (lvlNodes l0.val).length)) = lo64 v)
    (hhi : s'.getMem (BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * (lvlNodes l0.val).length + 8)) = hi64 v)
    (hother : ∀ a : Word,
      a ≠ BitVec.ofNat 64 (0x3500 + 8 * l0.val) →
      a ≠ BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * (lvlNodes l0.val).length) →
      a ≠ BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * (lvlNodes l0.val).length + 8) →
      s'.getMem a = s.getMem a) :
    OctLvlLoaded (fun l => if l = l0.val then lvlNodes l ++ [v] else lvlNodes l) s' := by
  intro l
  have hl0_lt := l0.isLt
  have hl_lt := l.isLt
  rcases hlvl l with ⟨hl_le, hl_cnt, hl_el⟩
  by_cases heq : l.val = l0.val
  · simp only [heq, ite_true, List.length_append, List.length_singleton]
    refine ⟨by omega, hcnt, fun i hi => ?_⟩
    by_cases hilt : i < (lvlNodes l0.val).length
    · have hne_cnt : BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * i) ≠ BitVec.ofNat 64 (0x3500 + 8 * l0.val) := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne_lo : BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * i) ≠
          BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * (lvlNodes l0.val).length) := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne_hi : BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * i) ≠
          BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * (lvlNodes l0.val).length + 8) := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne_cnt' : BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * i + 8) ≠ BitVec.ofNat 64 (0x3500 + 8 * l0.val) := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
      have hne_lo' : BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * i + 8) ≠
          BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * (lvlNodes l0.val).length) := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne_hi' : BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * i + 8) ≠
          BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * (lvlNodes l0.val).length + 8) := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      rw [hother _ hne_cnt hne_lo hne_hi, hother _ hne_cnt' hne_lo' hne_hi',
          List.getElem_append_left hilt]
      have hfin : l = l0 := Fin.ext heq
      subst hfin; exact hl_el i hilt
    · have hieq : i = (lvlNodes l0.val).length := by omega
      subst hieq
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
      exact ⟨hlo, hhi⟩
  · simp only [heq, ite_false]
    refine ⟨hl_le, ?_, fun i hi => ?_⟩
    · rw [hother _
        (by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)
        (by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)
        (by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)]
      exact hl_cnt
    · have hne1 : BitVec.ofNat 64 (0x4000 + 256 * l.val + 16 * i) ≠ BitVec.ofNat 64 (0x3500 + 8 * l0.val) := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne2 : BitVec.ofNat 64 (0x4000 + 256 * l.val + 16 * i) ≠
          BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * (lvlNodes l0.val).length) := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne3 : BitVec.ofNat 64 (0x4000 + 256 * l.val + 16 * i) ≠
          BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * (lvlNodes l0.val).length + 8) := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne1' : BitVec.ofNat 64 (0x4000 + 256 * l.val + 16 * i + 8) ≠ BitVec.ofNat 64 (0x3500 + 8 * l0.val) := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne2' : BitVec.ofNat 64 (0x4000 + 256 * l.val + 16 * i + 8) ≠
          BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * (lvlNodes l0.val).length) := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne3' : BitVec.ofNat 64 (0x4000 + 256 * l.val + 16 * i + 8) ≠
          BitVec.ofNat 64 (0x4000 + 256 * l0.val + 16 * (lvlNodes l0.val).length + 8) := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      rw [hother _ hne1 hne2 hne3, hother _ hne1' hne2' hne3']
      exact hl_el i hi

/-! #### 4a. Base-level harvest (`idx 324 -> 339`) and `exec_cporsTree_base` (`t = 0`) -/

private theorem blkCpBaseHarvPrep_spec (s : MachineState) :
    let st := blkCpBaseHarvPrep.res.toState s
    st.pc = pcAt 331 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    st.getReg a0 = s.getReg a0 ∧ st.getReg a1 = s.getReg a1 ∧ st.getReg a2 = s.getReg a2 ∧
    st.getReg t0 = (s.getMem 0x3500#64 <<< ((4#64 : Word).toNat % 64)) + 0x4000#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpBaseHarvPrep_mem (s : MachineState) :
    (blkCpBaseHarvPrep.res.toState s).getMem 0x3500#64 = s.getMem 0x3500#64 + 1#64 ∧
    (∀ a : Word, a ≠ 0x3500#64 → (blkCpBaseHarvPrep.res.toState s).getMem a = s.getMem a) := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpBaseHarvPrep.res]; rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBaseHarvPrep.res]; rw [memEval_const_ne _ _ _ _ _ ha]; rfl

private theorem blkCpBasePickR_spec (s : MachineState) :
    let st := blkCpBasePickR.res.toState s
    st.pc = pcAt IDX_cpBaseHash ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    st.getReg a0 = s.getReg a0 ∧ st.getReg a1 = s.getReg a1 ∧ st.getReg a2 = s.getReg a2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpBasePickL_spec (s : MachineState) :
    let st := blkCpBasePickL.res.toState s
    st.pc = pcAt IDX_cpBaseHash ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    st.getReg a0 = s.getReg a0 ∧ st.getReg a1 = s.getReg a1 ∧ st.getReg a2 = s.getReg a2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpBasePickR_mem (s : MachineState) (cnt : Nat) (_hcnt : cnt < 16)
    (ht0 : s.getReg t0 = BitVec.ofNat 64 (0x4000 + 16 * cnt)) :
    let st := blkCpBasePickR.res.toState s
    st.getMem (BitVec.ofNat 64 (0x4000 + 16 * cnt)) = s.getReg a0 ∧
    st.getMem (BitVec.ofNat 64 (0x4000 + 16 * cnt + 8)) = s.getReg a1 ∧
    (∀ a : Word, a ≠ BitVec.ofNat 64 (0x4000 + 16 * cnt) →
      a ≠ BitVec.ofNat 64 (0x4000 + 16 * cnt + 8) → st.getMem a = s.getMem a) := by
  have h0 : s.getReg t0 + 0#64 = BitVec.ofNat 64 (0x4000 + 16 * cnt) := by
    rw [ht0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have h8 : s.getReg t0 + 8#64 = BitVec.ofNat 64 (0x4000 + 16 * cnt + 8) := by
    rw [ht0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePickR.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h8]; simp [BitVec.toNat_ofNat]; omega),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h0])]
    rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePickR.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h8])]
    rfl
  · intro a hne0 hne8
    rw [Result_toState_getMem]; dsimp only [blkCpBasePickR.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h8]; exact fun h => hne8 (BitVec.eq_of_toNat_eq h)),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h0]; exact fun h => hne0 (BitVec.eq_of_toNat_eq h))]
    rfl

private theorem blkCpBasePickL_mem (s : MachineState) (cnt : Nat) (_hcnt : cnt < 16)
    (ht0 : s.getReg t0 = BitVec.ofNat 64 (0x4000 + 16 * cnt)) :
    let st := blkCpBasePickL.res.toState s
    st.getMem (BitVec.ofNat 64 (0x4000 + 16 * cnt)) = s.getMem (s.getReg sp + 24#64) ∧
    st.getMem (BitVec.ofNat 64 (0x4000 + 16 * cnt + 8)) = s.getMem (s.getReg sp + 32#64) ∧
    (∀ a : Word, a ≠ BitVec.ofNat 64 (0x4000 + 16 * cnt) →
      a ≠ BitVec.ofNat 64 (0x4000 + 16 * cnt + 8) → st.getMem a = s.getMem a) := by
  have h0 : s.getReg t0 + 0#64 = BitVec.ofNat 64 (0x4000 + 16 * cnt) := by
    rw [ht0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have h8 : s.getReg t0 + 8#64 = BitVec.ofNat 64 (0x4000 + 16 * cnt + 8) := by
    rw [ht0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePickL.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h8]; simp [BitVec.toNat_ofNat]; omega),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h0])]
    rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePickL.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h8])]
    rfl
  · intro a hne0 hne8
    rw [Result_toState_getMem]; dsimp only [blkCpBasePickL.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h8]; exact fun h => hne8 (BitVec.eq_of_toNat_eq h)),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h0]; exact fun h => hne0 (BitVec.eq_of_toNat_eq h))]
    rfl

theorem steps_cpBaseHarv (h0 h1 : Bool) (l0 l1 : Bytes 16)
    (lvlNodes : Nat → List (Bytes 16)) (s : MachineState)
    (hpc : s.pc = pcAt 324)
    (hsp_lo : 0xF00000 ≤ (s.getReg sp).toNat)
    (hsp_hi : (s.getReg sp).toNat + 48 ≤ MEMORY_BYTES)
    (hsp_al : (s.getReg sp).toNat % 8 = 0)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs1 : s.getReg s1 = if h0 then 1#64 else 0#64)
    (ha0 : s.getReg a0 = lo64 l1)
    (ha1 : s.getReg a1 = hi64 l1)
    (ha2 : s.getReg a2 = if h1 then 1#64 else 0#64)
    (hl0_lo : s.getMem (s.getReg sp + 24#64) = lo64 l0)
    (hl0_hi : s.getMem (s.getReg sp + 32#64) = hi64 l0)
    (hlvl : OctLvlLoaded lvlNodes s)
    (hcap : h0 ≠ h1 → (lvlNodes 0).length < 16) :
    let emitted := if !h0 && h1 then [l0] else if h0 && !h1 then [l1] else []
    ∃ (st' : MachineState) (n : Nat),
      n ≤ 1 + blkCpBaseHarvPrep.res.steps + 1 + blkCpBasePickL.res.steps ∧
      Steps signImage s n n st' ∧
      st'.pc = pcAt IDX_cpBaseHash ∧
      CalleeSavedEq s st' ∧
      st'.getReg a0 = lo64 l1 ∧ st'.getReg a1 = hi64 l1 ∧
      st'.getReg a2 = (if h1 then 1#64 else 0#64) ∧
      OctLvlLoaded (fun l => if l = 0 then lvlNodes 0 ++ emitted else lvlNodes l) st' ∧
      (∀ a : Word, a ≠ 0x3500#64 → (a.toNat < 0x4000 ∨ 0x5100 ≤ a.toNat) → st'.getMem a = s.getMem a) := by
  intro emitted
  have hf324 : fetch signImage s = some (.base (.BEQ s1 a2 0x3C#13)) := fetch_sign (i := 324) hpc rfl
  by_cases heq : h0 = h1
  · subst heq
    have h324 : Steps signImage s 1 1 (s.setPC (pcAt IDX_cpBaseHash)) :=
      (step_beq_taken hf324 (by rw [hs1, ha2])).of_state_eq (by rw [hpc]; rfl)
    have hem : emitted = [] := by dsimp only [emitted]; cases h0 <;> rfl
    refine ⟨s.setPC (pcAt IDX_cpBaseHash), 1, by omega, h324, rfl, calleeSaved_setPC _ _,
      ha0, ha1, ha2, ?_, fun _ _ _ => rfl⟩
    have hlvl' : (fun l => if l = 0 then lvlNodes 0 ++ emitted else lvlNodes l) = lvlNodes := by
      funext l; simp only [hem, List.append_nil]; split_ifs with h <;> [rw [h]; rfl]
    rw [hlvl']; exact hlvl
  · have hne : s.getReg s1 ≠ s.getReg a2 := by
      rw [hs1, ha2]; cases h0 <;> cases h1 <;> first | exact absurd rfl heq | decide
    have h324 : Steps signImage s 1 1 (s.setPC (pcAt 325)) :=
      (step_beq_not_taken hf324 hne).of_state_eq (by rw [hpc]; rfl)
    set s1' := s.setPC (pcAt 325)
    have hblkP := (pathRun_sound cfgNA signImage (pcAt 331) s1' 15 (pcAt 325) stGpS11
      blkCpBaseHarvPrep.res blkCpBaseHarvPrep (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq s1' (pcAt 325) rfl hgp hs11] at hblkP
    set s2 := blkCpBaseHarvPrep.res.toState s1'
    have hr2 := blkCpBaseHarvPrep_spec s1'
    have hm2 := blkCpBaseHarvPrep_mem s1'
    have hcnt_lt : (lvlNodes 0).length < 16 := hcap heq
    set cnt := (lvlNodes 0).length
    have hs_cnt : s.getMem 0x3500#64 = BitVec.ofNat 64 cnt := (hlvl ⟨0, by decide⟩).2.1
    have h2_cnt : s2.getMem 0x3500#64 = BitVec.ofNat 64 (cnt + 1) := by
      rw [hm2.1]; simp only [s1', getMem_setPC, hs_cnt]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h2_t0 : s2.getReg t0 = BitVec.ofNat 64 (0x4000 + 16 * cnt) := by
      rw [hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simp only [s1', getMem_setPC, hs_cnt]
      change (BitVec.ofNat 64 cnt <<< 4) + 0x4000#64 = _
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
    have h2_cs : CalleeSavedEq s s2 :=
      ⟨hr2.2.1, hr2.2.2.1.trans hgp.symm, hr2.2.2.2.1, hr2.2.2.2.2.1, hr2.2.2.2.2.2.1,
       hr2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.2.1,
       hr2.2.2.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs11.symm⟩
    have hf331 : fetch signImage s2 = some (.base (.BEQ s1 zero 0x10#13)) := fetch_sign (i := 331) hr2.1 rfl
    have hsc := blkCpBasePick_sc
    have hnat0 : (BitVec.ofNat 64 (0x4000 + 16 * cnt)).toNat = 0x4000 + 16 * cnt := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hnat8 : (BitVec.ofNat 64 (0x4000 + 16 * cnt) + 8#64).toNat = 0x4000 + 16 * cnt + 8 := by
      rw [BitVec.toNat_add, hnat0, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
    have haddr_av : accessValid (BitVec.ofNat 64 (0x4000 + 16 * cnt)) 8 = true ∧
        accessValid (BitVec.ofNat 64 (0x4000 + 16 * cnt) + 8#64) 8 = true :=
      ⟨accessValid_8_of_bounds (by rw [hnat0]; omega) (by rw [hnat0]; unfold MEMORY_BYTES; omega),
       accessValid_8_of_bounds (by rw [hnat8]; omega) (by rw [hnat8]; unfold MEMORY_BYTES; omega)⟩
    cases h0 with
    | false =>
      have hh1 : h1 = true := by cases h1 <;> [exact absurd rfl heq; rfl]
      subst hh1
      have h331 : Steps signImage s2 1 1 (s2.setPC (pcAt IDX_cpBasePickLeft)) :=
        (step_beq_taken hf331 (by rw [hr2.2.2.2.2.1, show s1'.getReg s1 = s.getReg s1 from rfl, hs1, getReg_zero]; rfl)).of_state_eq (by rw [hr2.1]; rfl)
      set s3 := s2.setPC (pcAt IDX_cpBasePickLeft)
      have hblkL := (pathRun_sound cfgNA signImage (pcAt IDX_cpBaseHash) s3 10 (pcAt IDX_cpBasePickLeft) stGpS11
        blkCpBasePickL.res blkCpBasePickL (by
          intro o ho; simp only [blkCpBasePickL.res, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl | rfl
          · change accessValid (s3.getReg t0 + 8#64) 8 = true; rw [show s3.getReg t0 = BitVec.ofNat 64 (0x4000 + 16 * cnt) from h2_t0]; exact haddr_av.2
          · change accessValid (s3.getReg t0 + 0#64) 8 = true; rw [show s3.getReg t0 = BitVec.ofNat 64 (0x4000 + 16 * cnt) from h2_t0, BitVec.add_zero]; exact haddr_av.1
          · change accessValid (s3.getReg sp + 32#64) 8 = true; rw [show s3.getReg sp = s.getReg sp from hr2.2.1]
            exact (sp_off_add (s.getReg sp) 32 hsp_lo (by omega) hsp_al (by decide)).2
          · change accessValid (s3.getReg sp + 24#64) 8 = true; rw [show s3.getReg sp = s.getReg sp from hr2.2.1]
            exact (sp_off_add (s.getReg sp) 24 hsp_lo (by omega) hsp_al (by decide)).2)).1
      rw [stGpS11_toState_eq s3 (pcAt IDX_cpBasePickLeft) rfl hr2.2.2.1 hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hblkL
      set s4 := blkCpBasePickL.res.toState s3
      have hr4 := blkCpBasePickL_spec s3
      have hm4 := blkCpBasePickL_mem s3 cnt hcnt_lt h2_t0
      have h4_cs : CalleeSavedEq s s4 :=
        calleeSaved_trans h2_cs (calleeSaved_trans (calleeSaved_setPC _ _)
          ⟨hr4.2.1, hr4.2.2.1.trans hr2.2.2.1.symm, hr4.2.2.2.1, hr4.2.2.2.2.1, hr4.2.2.2.2.2.1,
           hr4.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.1,
           hr4.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩)
      have hsp24_ne : s.getReg sp + 24#64 ≠ 0x3500#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [(sp_off_add _ 24 hsp_lo (by omega) hsp_al (by decide)).1] at this; simp at this; omega
      have hsp32_ne : s.getReg sp + 32#64 ≠ 0x3500#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [(sp_off_add _ 32 hsp_lo (by omega) hsp_al (by decide)).1] at this; simp at this; omega
      refine ⟨s4, 1 + blkCpBaseHarvPrep.res.steps + 1 + blkCpBasePickL.res.steps, le_refl _,
        Steps.of_eq (Steps.trans h324 (Steps.trans hblkP (Steps.trans h331 hblkL))) (by omega) (by omega),
        hr4.1, h4_cs, hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha0),
        hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha1),
        hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha2),
        ?_, fun a ha35 ha40 => by
          rw [hm4.2.2 a (by intro h; subst h; simp [BitVec.toNat_ofNat] at ha40; omega)
                (by intro h; subst h; simp [BitVec.toNat_ofNat] at ha40; omega)]
          exact hm2.2 a ha35⟩
      have hlvl_upd := octLvl_append_update lvlNodes ⟨0, by decide⟩ l0 s s4 hlvl hcnt_lt
        (by change s4.getMem 0x3500#64 = BitVec.ofNat 64 (cnt + 1)
            rw [hm4.2.2 0x3500#64 (by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)
                  (by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)]
            exact h2_cnt)
        (by rw [show 0x4000 + 256 * 0 + 16 * cnt = 0x4000 + 16 * cnt by omega, hm4.1]
            simp only [s3, getMem_setPC]; rw [show s3.getReg sp = s.getReg sp from hr2.2.1, hm2.2 _ hsp24_ne]; exact hl0_lo)
        (by rw [show 0x4000 + 256 * 0 + 16 * cnt + 8 = 0x4000 + 16 * cnt + 8 by omega, hm4.2.1]
            simp only [s3, getMem_setPC]; rw [show s3.getReg sp = s.getReg sp from hr2.2.1, hm2.2 _ hsp32_ne]; exact hl0_hi)
        (fun a h1' h2' h3' => by
          rw [show 0x4000 + 256 * 0 + 16 * cnt = 0x4000 + 16 * cnt by omega] at h2' h3'
          rw [hm4.2.2 a h2' h3']; exact hm2.2 a h1')
      have hfun : (fun l => if l = 0 then lvlNodes l ++ [l0] else lvlNodes l) =
          (fun l => if l = 0 then lvlNodes 0 ++ emitted else lvlNodes l) := by
        funext l; by_cases h : l = 0 <;> simp [h, emitted]
      rw [← hfun]; exact hlvl_upd
    | true =>
      have hh1 : h1 = false := by cases h1 <;> [rfl; exact absurd rfl heq]
      subst hh1
      have h331 : Steps signImage s2 1 1 (s2.setPC (pcAt 332)) :=
        (step_beq_not_taken hf331 (by rw [hr2.2.2.2.2.1, show s1'.getReg s1 = s.getReg s1 from rfl, hs1, getReg_zero]; decide)).of_state_eq (by rw [hr2.1]; rfl)
      set s3 := s2.setPC (pcAt 332)
      have hblkR := (pathRun_sound cfgNA signImage (pcAt IDX_cpBaseHash) s3 10 (pcAt 332) stGpS11
        blkCpBasePickR.res blkCpBasePickR (by
          intro o ho; simp only [blkCpBasePickR.res, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl
          · change accessValid (s3.getReg t0 + 8#64) 8 = true; rw [show s3.getReg t0 = BitVec.ofNat 64 (0x4000 + 16 * cnt) from h2_t0]; exact haddr_av.2
          · change accessValid (s3.getReg t0 + 0#64) 8 = true; rw [show s3.getReg t0 = BitVec.ofNat 64 (0x4000 + 16 * cnt) from h2_t0, BitVec.add_zero]; exact haddr_av.1)).1
      rw [stGpS11_toState_eq s3 (pcAt 332) rfl hr2.2.2.1 hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hblkR
      set s4 := blkCpBasePickR.res.toState s3
      have hr4 := blkCpBasePickR_spec s3
      have hm4 := blkCpBasePickR_mem s3 cnt hcnt_lt h2_t0
      have h4_cs : CalleeSavedEq s s4 :=
        calleeSaved_trans h2_cs (calleeSaved_trans (calleeSaved_setPC _ _)
          ⟨hr4.2.1, hr4.2.2.1.trans hr2.2.2.1.symm, hr4.2.2.2.1, hr4.2.2.2.2.1, hr4.2.2.2.2.2.1,
           hr4.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.1,
           hr4.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩)
      refine ⟨s4, 1 + blkCpBaseHarvPrep.res.steps + 1 + blkCpBasePickR.res.steps, by omega,
        Steps.of_eq (Steps.trans h324 (Steps.trans hblkP (Steps.trans h331 hblkR))) (by omega) (by omega),
        hr4.1, h4_cs, hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha0),
        hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha1),
        hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha2),
        ?_, fun a ha35 ha40 => by
          rw [hm4.2.2 a (by intro h; subst h; simp [BitVec.toNat_ofNat] at ha40; omega)
                (by intro h; subst h; simp [BitVec.toNat_ofNat] at ha40; omega)]
          exact hm2.2 a ha35⟩
      have hlvl_upd := octLvl_append_update lvlNodes ⟨0, by decide⟩ l1 s s4 hlvl hcnt_lt
        (by change s4.getMem 0x3500#64 = BitVec.ofNat 64 (cnt + 1)
            rw [hm4.2.2 0x3500#64 (by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)
                  (by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)]
            exact h2_cnt)
        (by rw [show 0x4000 + 256 * 0 + 16 * cnt = 0x4000 + 16 * cnt by omega, hm4.1]
            exact hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha0)
        (by rw [show 0x4000 + 256 * 0 + 16 * cnt + 8 = 0x4000 + 16 * cnt + 8 by omega, hm4.2.1]
            exact hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha1)
        (fun a h1' h2' h3' => by
          rw [show 0x4000 + 256 * 0 + 16 * cnt = 0x4000 + 16 * cnt by omega] at h2' h3'
          rw [hm4.2.2 a h2' h3']; exact hm2.2 a h1')
      have hfun : (fun l => if l = 0 then lvlNodes l ++ [l1] else lvlNodes l) =
          (fun l => if l = 0 then lvlNodes 0 ++ emitted else lvlNodes l) := by
        funext l; by_cases h : l = 0 <;> simp [h, emitted]
      rw [← hfun]; exact hlvl_upd

end ShrincsGolfCandidate.W3.Ref.SignCpors

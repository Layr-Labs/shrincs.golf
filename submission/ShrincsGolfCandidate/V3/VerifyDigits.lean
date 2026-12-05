import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.VerifyDigits

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Digits
open BigOperators

set_option maxRecDepth 24000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

inductive Half where
  | low | high
  deriving DecidableEq

namespace Half

def headPc : Half → Word
  | .low => 0x1bc0
  | .high => 0x1bf0

def bodyPc : Half → Word
  | .low => 0x1bc4
  | .high => 0x1bf4

def donePc : Half → Word
  | .low => 0x1be8
  | .high => 0x1c18

def countReg : Half → Reg
  | .low => .x21
  | .high => .x22

shrincs_block lowBranch := symRunAux {} (Images.verifyCode.drop 752) 0x1bc0 1 SymState.init
shrincs_block highBranch := symRunAux {} (Images.verifyCode.drop 764) 0x1bf0 1 SymState.init
shrincs_block lowBody := pathRun {} image 0x1bc0 10 0x1bc4 SymState.init
shrincs_block highBody := pathRun {} image 0x1bf0 10 0x1bf4 SymState.init

private def branchResult : Half → Result
  | .low => lowBranch.res
  | .high => highBranch.res

private def bodyResult : Half → Result
  | .low => lowBody.res
  | .high => highBody.res

def addr (j : Nat) : Word := BitVec.ofNat 64 (0x2320 + 8 * j)

structure Head (m : Half) (s : MachineState) (w count j pos sum odd : Nat) (value : Word) : Prop where
  pc : s.pc = m.headPc
  radix : s.getReg .x19 = BitVec.ofNat 64 w
  limit : s.getReg m.countReg = BitVec.ofNat 64 count
  index : s.getReg .x7 = BitVec.ofNat 64 j
  ptr : s.getReg .x28 = addr pos
  accum : s.getReg .x29 = BitVec.ofNat 64 sum
  oddReg : s.getReg .x12 = BitVec.ofNat 64 odd
  value : s.getReg .x6 = value

private theorem branchPath (m : Half) (s : MachineState) (hp : s.pc = m.headPc) :
    Steps image s 1 1 (m.branchResult.toState s) := by
  cases m
  · exact block_steps lowBranch (codeAt_drop image 0x1bc0 752 rfl (by decide)) trivial (init_entry s hp)
  · exact block_steps highBranch (codeAt_drop image 0x1bf0 764 rfl (by decide)) trivial (init_entry s hp)

private theorem branchPc (m : Half) {s : MachineState} {w count j pos sum odd : Nat} {value : Word}
    (st : m.Head s w count j pos sum odd value) (hc : count ≤ 11) (hj : j ≤ count) :
    (m.branchResult.toState s).pc = if j < count then m.bodyPc else m.donePc := by
  have eq : (m.branchResult.toState s).pc =
      if !BitVec.ult (s.getReg .x7) (s.getReg m.countReg) then m.donePc else m.bodyPc := by
    cases m <;> rfl
  rw [eq, st.index, st.limit, wordUlt (by omega) (by omega)]
  by_cases h : j < count <;> simp [h]

private theorem addr_next (pos : Nat) : addr pos + BitVec.ofNat 64 8 = addr (pos + 1) := by
  unfold addr
  rw [ofNat64_add]
  congr 1

theorem addr_toNat (pos : Nat) (bound : pos ≤ 22) : (addr pos).toNat = 0x2320 + 8 * pos :=
  Nat.mod_eq_of_lt (by omega)

theorem addr_injective_small {i j : Nat} (hi : i ≤ 22) (hj : j ≤ 22)
    (diff : i ≠ j) : addr i ≠ addr j := by
  intro eq
  have same := congrArg BitVec.toNat eq
  rw [addr_toNat _ hi, addr_toNat _ hj] at same
  omega

def frameRegs : List Reg := [.x1, .x3, .x8, .x9, .x14, .x15, .x18, .x19, .x20, .x21, .x22,
    .x23, .x24, .x25, .x26, .x27, .x31]

private theorem amount {w : Nat} (hw : 0 < w) (hb : w ≤ 67) (v : Word) :
    rv64_remu v (BitVec.ofNat 64 w) = BitVec.ofNat 64 (v.toNat % w) := by
  have fit : v.toNat % w < 2 ^ 64 := (Nat.mod_lt v.toNat hw).trans (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [wordRem_toNat _ _ hw (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

private theorem quotient {w : Nat} (hw : 0 < w) (hb : w ≤ 67) (v : Word) :
    rv64_divu v (BitVec.ofNat 64 w) = BitVec.ofNat 64 (v.toNat / w) := by
  apply BitVec.eq_of_toNat_eq
  rw [wordDiv_toNat _ _ hw (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt v.isLt)]

private theorem mod_one_bit (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (if n % 2 = 1 then 1 else 0) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]
  by_cases h : n % 2 = 1
  · rw [if_pos h, h]
  · have h0 : n % 2 = 0 := by omega
    rw [if_neg h, h0]

private theorem digit_step (m : Half) {s : MachineState} {w count j pos sum odd : Nat} {value : Word}
    (st : m.Head s w count j pos sum odd value) (hw : 0 < w) (hb : w ≤ 67)
    (hc : count ≤ 11) (hj : j < count) (hp : pos < 22) :
    ∃ t, Steps image s 10 16 t ∧
      m.Head t w count (j + 1) (pos + 1) (sum + value.toNat % w)
        (odd + if (value.toNat % w) % 2 = 1 then 1 else 0) (BitVec.ofNat 64 (value.toNat / w)) ∧
      (∀ r ∈ frameRegs, t.getReg r = s.getReg r) ∧
      ∀ a : Word, t.getMem a =
        if a = addr pos then BitVec.ofNat 64 (value.toNat % w) else s.getMem a := by
  let b := m.branchResult.toState s
  let t := m.bodyResult.toState b
  have pc := (branchPc m st hc hj.le).trans (if_pos hj)
  have stPath : Steps image b 9 15 t := by
    have ok : accessValid (s.getReg .x28) 8 = true := by
      rw [st.ptr]
      apply validDword
      · have : MEMORY_BYTES = 16777216 := rfl
        omega
      · omega
    have bok : accessValid (b.getReg .x28) 8 = true := by cases m <;> exact ok
    cases m
    · exact path_steps lowBody (by simpa only [lowBody.res, Result.obligs, Oblig.all, Oblig.holds,
        Addr.eval, E.eval, Result.toState_getReg, BitVec.add_zero] using bok) (init_entry b pc)
    · exact path_steps highBody (by simpa only [highBody.res, Result.obligs, Oblig.all, Oblig.holds,
        Addr.eval, E.eval, Result.toState_getReg, BitVec.add_zero] using bok) (init_entry b pc)
  have rem : rv64_remu (s.getReg .x6) (s.getReg .x19) = BitVec.ofNat 64 (value.toNat % w) := by
    rw [st.value, st.radix, amount hw hb]
  refine ⟨t, (branchPath m s st.pc).trans stPath, ?_, ?_, ?_⟩
  · refine ⟨by cases m <;> rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases m <;> exact st.radix
    · cases m <;> exact st.limit
    · have eq : t.getReg .x7 = s.getReg .x7 + BitVec.ofNat 64 1 := by cases m <;> rfl
      rw [eq, st.index, ofNat64_add]
    · have eq : t.getReg .x28 = s.getReg .x28 + BitVec.ofNat 64 8 := by cases m <;> rfl
      rw [eq, st.ptr, addr_next]
    · have eq : t.getReg .x29 = s.getReg .x29 + rv64_remu (s.getReg .x6) (s.getReg .x19) := by
        cases m <;> rfl
      rw [eq, st.accum, rem, ofNat64_add]
    · have eq : t.getReg .x12 = s.getReg .x12 + (rv64_remu (s.getReg .x6) (s.getReg .x19) &&& 1#64) := by
        cases m <;> rfl
      rw [eq, st.oddReg, rem, mod_one_bit _ ((Nat.mod_lt _ hw).trans (by omega)), ofNat64_add]
    · have eq : t.getReg .x6 = rv64_divu (s.getReg .x6) (s.getReg .x19) := by cases m <;> rfl
      rw [eq, st.value, st.radix, quotient hw hb]
  · intro r hr
    simp only [frameRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    cases m <;>
      rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r <;> rfl
  · intro a
    have eq : t.getMem a = if a = s.getReg .x28 then rv64_remu (s.getReg .x6) (s.getReg .x19)
        else s.getMem a := by
      cases m <;> simp only [t, bodyResult, lowBody.res, highBody.res, Result.toState_getMem,
        memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero] <;> rfl
    rw [eq, st.ptr, rem]

/-- A base-w decoding loop writes consecutive digits and adds their sum and odd-digit count to the
incoming accumulators. -/
theorem digits_path (m : Half) (s : MachineState) (w count pos sum odd : Nat) (value : Word)
    (st : m.Head s w count 0 pos sum odd value) (hw : 0 < w) (hb : w ≤ 67)
    (hc : count ≤ 11) (hpos : pos + count ≤ 22) :
    ∃ t, Steps image s (10 * count + 1) (16 * count + 1) t ∧ t.pc = m.donePc ∧
      t.getReg .x28 = addr (pos + count) ∧
      t.getReg .x29 = BitVec.ofNat 64 (sum + ∑ j ∈ Finset.range count, baseWDigit w value.toNat j) ∧
      t.getReg .x12 = BitVec.ofNat 64 (odd + ∑ j ∈ Finset.range count, if baseWDigit w value.toNat j % 2 = 1 then 1 else 0) ∧
      (∀ r ∈ frameRegs, t.getReg r = s.getReg r) ∧
      ∀ a : Word, t.getMem a =
        if ∃ j < count, a = addr (pos + j) then
          BitVec.ofNat 64 (baseWDigit w value.toNat ((a.toNat - (addr pos).toNat) / 8))
        else s.getMem a := by
  have loop (j : Nat) (hj : j ≤ count) :
      ∃ t, Steps image s (10 * j) (16 * j) t ∧
        m.Head t w count j (pos + j)
          (sum + ∑ k ∈ Finset.range j, baseWDigit w value.toNat k)
          (odd + ∑ k ∈ Finset.range j, if baseWDigit w value.toNat k % 2 = 1 then 1 else 0)
          (BitVec.ofNat 64 (value.toNat / w ^ j)) ∧
        (∀ r ∈ frameRegs, t.getReg r = s.getReg r) ∧
        ∀ a : Word, t.getMem a =
          if ∃ k < j, a = addr (pos + k) then
            BitVec.ofNat 64 (baseWDigit w value.toNat ((a.toNat - (addr pos).toNat) / 8))
          else s.getMem a := by
    induction j with
    | zero =>
      refine ⟨s, .refl _, ?_, fun _ _ => rfl, fun a => ?_⟩
      · have roundtrip : BitVec.ofNat 64 value.toNat = value :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt value.isLt)
        simpa only [Nat.add_zero, Finset.range_zero, Finset.sum_empty, pow_zero,
          Nat.div_one, roundtrip] using st
      · simp
    | succ j ih =>
      obtain ⟨b, prefixPath, head, regs, mem⟩ := ih (by omega)
      obtain ⟨t, next, cursor, moreRegs, updated⟩ := digit_step m head hw hb hc (by omega) (by omega)
      have elt : (BitVec.ofNat 64 (value.toNat / w ^ j)).toNat = value.toNat / w ^ j :=
        Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt value.isLt)
      rw [elt, Nat.div_div_eq_div_mul, ← pow_succ,
        show sum + (∑ k ∈ Finset.range j, baseWDigit w value.toNat k) +
          (value.toNat / w ^ j) % w = sum + ∑ k ∈ Finset.range (j + 1), baseWDigit w value.toNat k by
          rw [Finset.sum_range_succ, Nat.add_assoc]; rfl,
        show odd + (∑ k ∈ Finset.range j, if baseWDigit w value.toNat k % 2 = 1 then 1 else 0) +
          (if (value.toNat / w ^ j) % w % 2 = 1 then 1 else 0) =
          odd + ∑ k ∈ Finset.range (j + 1), if baseWDigit w value.toNat k % 2 = 1 then 1 else 0 by
          rw [Finset.sum_range_succ, Nat.add_assoc]; rfl,
        show pos + j + 1 = pos + (j + 1) by omega] at cursor
      refine ⟨t, (prefixPath.trans next).of_eq (by omega) (by omega), cursor,
        fun r hr => (moreRegs r hr).trans (regs r hr), ?_⟩
      intro a
      rw [updated]
      by_cases last : a = addr (pos + j)
      · rw [if_pos last, if_pos ⟨j, by omega, last⟩, elt, last,
          addr_toNat _ (by omega), addr_toNat _ (by omega),
          show (0x2320 + 8 * (pos + j) - (0x2320 + 8 * pos)) / 8 = j by omega]
        rfl
      · rw [if_neg last, mem]
        have eq : (∃ k < j, a = addr (pos + k)) ↔ ∃ k < j + 1, a = addr (pos + k) := by
          constructor
          · rintro ⟨k, hk, ha⟩
            exact ⟨k, by omega, ha⟩
          · rintro ⟨k, hk, ha⟩
            have ne : k ≠ j := by intro h; subst k; exact last ha
            exact ⟨k, by omega, ha⟩
        simp only [eq]
  obtain ⟨b, steps, head, regs, mem⟩ := loop count (by omega)
  let t := m.branchResult.toState b
  have jump := branchPath m b head.pc
  have pc := (branchPc m head hc (by omega)).trans (if_neg (Nat.lt_irrefl _))
  refine ⟨t, steps.trans jump, pc, ?_, ?_, ?_, ?_, ?_⟩
  · cases m <;> exact head.ptr
  · cases m <;> exact head.accum
  · cases m <;> exact head.oddReg
  · intro r hr
    have same : t.getReg r = b.getReg r := by cases m <;> cases r <;> rfl
    exact same.trans (regs r hr)
  · intro a
    have same : t.getMem a = b.getMem a := by cases m <;> rfl
    exact same.trans (mem a)

end Half

shrincs_block guardCheck := symRunAux {} (Images.verifyCode.drop 736) 0x1b80 4 (pin SymState.init .x3 0x2200)
shrincs_block loadDigest := pathRun {} image 0x1ba0 5 0x1b90 (pin SymState.init .x3 0x2200)
shrincs_block loLimitBranch := symRunAux {} (Images.verifyCode.drop 744) 0x1ba0 1 SymState.init
shrincs_block hiLimitBranch := symRunAux {} (Images.verifyCode.drop 745) 0x1ba4 1 SymState.init
shrincs_block startLow := pathRun {} image 0x1bc0 7 0x1ba8 SymState.init
shrincs_block startHigh := pathRun {} image 0x1bf0 3 0x1be8 SymState.init
shrincs_block checkSum := symRunAux {} (Images.verifyCode.drop 774) 0x1c18 1 SymState.init
shrincs_block checkOdd := symRunAux {} (Images.verifyCode.drop 775) 0x1c1c 3 SymState.init
shrincs_block acceptJump := pathRun {} image 0x1c48 2 0x1c28 SymState.init

structure DigitCheckHead (s : MachineState) (layer : Fin 4) (lo hi : Word) : Prop where
  pc : s.pc = 0x1ba0
  lowValue : s.getReg .x14 = lo
  highValue : s.getReg .x15 = hi
  radix : s.getReg .x19 = BitVec.ofNat 64 (htW layer)
  lowCount : s.getReg .x21 = BitVec.ofNat 64 (htLLo layer)
  highCount : s.getReg .x22 = BitVec.ofNat 64 (htLHi layer)
  lowLimit : s.getReg .x23 = BitVec.ofNat 64 (htLimLo layer)
  highLimit : s.getReg .x24 = BitVec.ofNat 64 (htLimHi layer)
  sumLimit : s.getReg .x25 = BitVec.ofNat 64 (htTargetSum layer)
  maxOddMem : s.getMem 0x24e8 = BitVec.ofNat 64 (htMaxOdd layer)

private theorem lowCount_le (l : Fin 4) : htLLo l ≤ 11 := by fin_cases l <;> decide
private theorem highCount_le (l : Fin 4) : htLHi l ≤ 11 := by fin_cases l <;> decide
private theorem radix_le (l : Fin 4) : htW l ≤ 67 := by fin_cases l <;> decide
private theorem maxOdd_lt (l : Fin 4) : htMaxOdd l < 2 ^ 64 := by fin_cases l <;> decide

private theorem wotsAccept_iff (layer : Fin 4) (lo hi : Word) :
    wotsAccept layer lo hi = true ↔
      ((lo.toNat < htLimLo layer ∧ hi.toNat < htLimHi layer) ∧
        digitSum layer lo hi = htTargetSum layer) ∧
        oddCount layer lo hi ≤ htMaxOdd layer := by
  dsimp only [wotsAccept]
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq]

private theorem digitSum_parts (layer : Fin 4) (lo hi : Word) :
    digitSum layer lo hi =
      (∑ j ∈ Finset.range (htLLo layer), baseWDigit (htW layer) lo.toNat j) +
      (∑ j ∈ Finset.range (htLHi layer), baseWDigit (htW layer) hi.toNat j) := by
  let f (j : Nat) :=
    if j < htLLo layer then baseWDigit (htW layer) lo.toNat j
    else baseWDigit (htW layer) hi.toNat (j - htLLo layer)
  change (∑ j : Fin (htLLo layer + htLHi layer), f j.val) = _
  rw [Fin.sum_univ_eq_sum_range f, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    exact if_pos (Finset.mem_range.mp hj)
  · apply Finset.sum_congr rfl
    intro j _
    unfold f
    simp only [show ¬(htLLo layer + j < htLLo layer) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem oddCount_parts (layer : Fin 4) (lo hi : Word) :
    oddCount layer lo hi =
      (∑ j ∈ Finset.range (htLLo layer), if baseWDigit (htW layer) lo.toNat j % 2 = 1 then 1 else 0) +
      (∑ j ∈ Finset.range (htLHi layer), if baseWDigit (htW layer) hi.toNat j % 2 = 1 then 1 else 0) := by
  let f (j : Nat) :=
    if (if j < htLLo layer then baseWDigit (htW layer) lo.toNat j
        else baseWDigit (htW layer) hi.toNat (j - htLLo layer)) % 2 = 1 then 1 else 0
  change (∑ j : Fin (htLLo layer + htLHi layer), f j.val) = _
  rw [Fin.sum_univ_eq_sum_range f, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    unfold f
    rw [if_pos (Finset.mem_range.mp hj)]
  · apply Finset.sum_congr rfl
    intro j _
    unfold f
    simp only [show ¬(htLLo layer + j < htLLo layer) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem digitSum_small (layer : Fin 4) (lo hi : Word) :
    digitSum layer lo hi ≤ 22 * 67 := by
  unfold digitSum
  have bound : (∑ _ : Fin (htL layer), (67 : Nat)) = htL layer * 67 := by simp
  calc
    _ ≤ ∑ _ : Fin (htL layer), (67 : Nat) := by
      exact Finset.sum_le_sum (fun j _ => (extractDigit_lt_w layer lo hi j).le.trans (radix_le layer))
    _ = htL layer * 67 := bound
    _ ≤ 22 * 67 := by have := htL_le_22 layer; omega

private theorem oddCount_small (layer : Fin 4) (lo hi : Word) :
    oddCount layer lo hi ≤ 22 := by
  unfold oddCount
  calc
    _ ≤ ∑ _ : Fin (htL layer), (1 : Nat) := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
    _ = htL layer := by simp
    _ ≤ 22 := htL_le_22 layer

private theorem target_small (layer : Fin 4) : htTargetSum layer < 2 ^ 64 := by fin_cases layer <;> decide

def CheckFrame (s t : MachineState) : Prop :=
  (∀ r ∈ Half.frameRegs, t.getReg r = s.getReg r) ∧
  ∀ a : Word, a.toNat < 0x2320 ∨ 0x23d0 ≤ a.toNat → t.getMem a = s.getMem a

private theorem CheckFrame.trans {s t u : MachineState} (first : CheckFrame s t) (last : CheckFrame t u) :
    CheckFrame s u :=
  ⟨fun r hr => (last.1 r hr).trans (first.1 r hr), fun a h => (last.2 a h).trans (first.2 a h)⟩

private theorem digitOutside (a : Word) (pos n : Nat) (bound : pos + n ≤ 22)
    (out : a.toNat < 0x2320 ∨ 0x23d0 ≤ a.toNat) :
    ¬ ∃ j < n, a = Half.addr (pos + j) := by
  rintro ⟨j, hj, ha⟩
  rw [ha, Half.addr_toNat _ (by omega)] at out
  omega

theorem digits_check {s : MachineState} {layer : Fin 4} {lo hi : Word}
    (st : DigitCheckHead s layer lo hi) :
    ∃ k c t, k ≤ 237 ∧ c ≤ 369 ∧ Steps image s k c t ∧
      t.pc = (if wotsAccept layer lo hi then 0x1c48 else 0x1c2c) ∧ CheckFrame s t ∧
      (wotsAccept layer lo hi = true →
        t.getReg .x12 = BitVec.ofNat 64 (oddCount layer lo hi) ∧
        ∀ j : Fin (htL layer),
          t.getMem (Half.addr j.val) = BitVec.ofNat 64 (extractDigit layer lo hi j)) := by
  let b := loLimitBranch.res.toState s
  have lBranch : Steps image s 1 1 b := block_steps loLimitBranch
    (codeAt_drop image 0x1ba0 744 rfl (by decide)) trivial (init_entry s st.pc)
  have lPc : b.pc = if lo.toNat < htLimLo layer then 0x1ba4 else 0x1c2c := by
    change (if !BitVec.ult (s.getReg .x14) (s.getReg .x23) then (0x1c2c : Word) else 0x1ba4) = _
    rw [st.lowValue, st.lowLimit]
    have hlim : (BitVec.ofNat 64 (htLimLo layer)).toNat = htLimLo layer := Nat.mod_eq_of_lt (htLimLo_lt layer)
    change (if !decide (lo.toNat < (BitVec.ofNat 64 (htLimLo layer)).toNat) then
      (0x1c2c : Word) else 0x1ba4) = _
    rw [hlim]
    by_cases h : lo.toNat < htLimLo layer <;> simp [h]
  have frameB : CheckFrame s b := ⟨fun r _ => by cases r <;> rfl, fun _ _ => rfl⟩
  by_cases hlo : lo.toNat < htLimLo layer
  · let mid := hiLimitBranch.res.toState b
    have hBranch : Steps image b 1 1 mid := block_steps hiLimitBranch
      (codeAt_drop image 0x1ba4 745 rfl (by decide)) trivial (init_entry b (lPc.trans (if_pos hlo)))
    have hPc : mid.pc = if hi.toNat < htLimHi layer then 0x1ba8 else 0x1c2c := by
      change (if !BitVec.ult (s.getReg .x15) (s.getReg .x24) then (0x1c2c : Word) else 0x1ba8) = _
      rw [st.highValue, st.highLimit]
      have hlim : (BitVec.ofNat 64 (htLimHi layer)).toNat = htLimHi layer := Nat.mod_eq_of_lt (htLimHi_lt layer)
      change (if !decide (hi.toNat < (BitVec.ofNat 64 (htLimHi layer)).toNat) then
        (0x1c2c : Word) else 0x1ba8) = _
      rw [hlim]
      by_cases h : hi.toNat < htLimHi layer <;> simp [h]
    have frameMid : CheckFrame s mid := ⟨fun r _ => by cases r <;> rfl, fun _ _ => rfl⟩
    by_cases hhi : hi.toNat < htLimHi layer
    · let start := startLow.res.toState mid
      have pre : Steps image mid 6 6 start := path_steps startLow trivial (init_entry mid (hPc.trans (if_pos hhi)))
      have head : Half.Head .low start (htW layer) (htLLo layer) 0 0 0 0 lo :=
        ⟨rfl, st.radix, st.lowCount, rfl, rfl, rfl, rfl, st.lowValue⟩
      have frameStart : CheckFrame s start := ⟨fun r hr => by
        simp only [Half.frameRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r <;> rfl,
        fun _ _ => rfl⟩
      let nlo := htLLo layer
      let nhi := htLHi layer
      let w := htW layer
      let slo := ∑ j ∈ Finset.range nlo, baseWDigit w lo.toNat j
      let olo := ∑ j ∈ Finset.range nlo, if baseWDigit w lo.toNat j % 2 = 1 then 1 else 0
      have blo := lowCount_le layer
      have bhi := highCount_le layer
      have bw := radix_le layer
      obtain ⟨afterLo, pathLo, nextLo, ptrLo, sumLo, oddLo, regsLo, memLo⟩ :=
        Half.digits_path .low start w nlo 0 0 0 lo head (htW_pos layer) bw blo (by omega)
      have loFrame : CheckFrame start afterLo := ⟨regsLo, fun a out => by
        rw [memLo, if_neg (digitOutside a 0 nlo (by omega) out)]⟩
      let startHi := startHigh.res.toState afterLo
      have prepHi : Steps image afterLo 2 2 startHi := path_steps startHigh trivial (init_entry afterLo nextLo)
      have frHi : CheckFrame afterLo startHi := ⟨fun r hr => by
        simp only [Half.frameRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r <;> rfl,
        fun _ _ => rfl⟩
      have headHi : Half.Head .high startHi w nhi 0 nlo slo olo hi :=
        ⟨rfl, (regsLo .x19 (by decide)).trans st.radix,
          (regsLo .x22 (by decide)).trans st.highCount, rfl, by
            change afterLo.getReg .x28 = Half.addr nlo
            simpa only [Nat.zero_add] using ptrLo,
          by
            change afterLo.getReg .x29 = BitVec.ofNat 64 slo
            simpa only [Nat.zero_add] using sumLo,
          by
            change afterLo.getReg .x12 = BitVec.ofNat 64 olo
            simpa only [Nat.zero_add] using oddLo,
          (regsLo .x15 (by decide)).trans st.highValue⟩
      obtain ⟨afterHi, pathHi, nextHi, _, sumHi, oddHi, regsHi, memHi⟩ :=
        Half.digits_path .high startHi w nhi nlo slo olo hi headHi (htW_pos layer) bw bhi (by omega)
      have hiFrame : CheckFrame startHi afterHi := ⟨regsHi, fun a out => by
        rw [memHi, if_neg (digitOutside a nlo nhi (by omega) out)]⟩
      let cs := checkSum.res.toState afterHi
      have stSum : Steps image afterHi 1 1 cs := block_steps checkSum
        (codeAt_drop image 0x1c18 774 rfl (by decide)) trivial (init_entry afterHi nextHi)
      have sumFrame : CheckFrame afterHi cs := ⟨fun r _ => by cases r <;> rfl, fun _ _ => rfl⟩
      have framePre := frameStart.trans (loFrame.trans (frHi.trans hiFrame))
      have regSum : afterHi.getReg .x29 = BitVec.ofNat 64 (digitSum layer lo hi) := by
        rw [sumHi, digitSum_parts]
      have regOdd : afterHi.getReg .x12 = BitVec.ofNat 64 (oddCount layer lo hi) := by
        rw [oddHi, oddCount_parts]
      have target : afterHi.getReg .x25 = BitVec.ofNat 64 (htTargetSum layer) :=
        (framePre.1 .x25 (by decide)).trans st.sumLimit
      have csPc : cs.pc = if digitSum layer lo hi = htTargetSum layer then 0x1c1c else 0x1c2c := by
        change (if afterHi.getReg .x29 != afterHi.getReg .x25 then (0x1c2c : Word) else 0x1c1c) = _
        rw [regSum, target]
        by_cases hit : digitSum layer lo hi = htTargetSum layer
        · rw [hit, if_pos rfl]; simp
        · have size := digitSum_small layer lo hi
          have ne := ofNat64_ne (by omega : digitSum layer lo hi < 2 ^ 64) (target_small layer) hit
          rw [if_neg hit]; simp [ne]
      by_cases hsum : digitSum layer lo hi = htTargetSum layer
      · let co := checkOdd.res.toState cs
        have stOdd : Steps image cs 3 3 co := block_steps checkOdd
          (codeAt_drop image 0x1c1c 775 rfl (by decide)) trivial (init_entry cs (csPc.trans (if_pos hsum)))
        have oddFrame : CheckFrame cs co := ⟨fun r hr => by
          simp only [Half.frameRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r <;> rfl,
          fun _ _ => rfl⟩
        have hmo : afterHi.getMem 0x24e8 = BitVec.ofNat 64 (htMaxOdd layer) :=
          (framePre.2 0x24e8 (Or.inr (by decide))).trans st.maxOddMem
        have coPc : co.pc = if oddCount layer lo hi ≤ htMaxOdd layer then 0x1c28 else 0x1c2c := by
          change (if BitVec.ult (afterHi.getMem 0x24e8) (afterHi.getReg .x12) then (0x1c2c : Word) else 0x1c28) = _
          rw [hmo, regOdd, wordUlt (maxOdd_lt layer) (by have := oddCount_small layer lo hi; omega)]
          by_cases hle : oddCount layer lo hi ≤ htMaxOdd layer
          · rw [if_pos hle, decide_eq_false (by omega)]; rfl
          · rw [if_neg hle, decide_eq_true (by omega)]; rfl
        by_cases hodd : oddCount layer lo hi ≤ htMaxOdd layer
        · let t := acceptJump.res.toState co
          have stJmp : Steps image co 1 1 t := path_steps acceptJump trivial (init_entry co (coPc.trans (if_pos hodd)))
          have jmpFrame : CheckFrame co t := ⟨fun r _ => by cases r <;> rfl, fun _ _ => rfl⟩
          have all := (((((((lBranch.trans hBranch).trans pre).trans pathLo).trans prepHi).trans pathHi).trans stSum).trans stOdd).trans stJmp
          have hacc : wotsAccept layer lo hi = true := (wotsAccept_iff _ _ _).mpr ⟨⟨⟨hlo, hhi⟩, hsum⟩, hodd⟩
          refine ⟨_, _, t, by omega, by omega, all, by rw [if_pos hacc]; rfl,
            framePre.trans (sumFrame.trans (oddFrame.trans jmpFrame)), ?_⟩
          intro _
          refine ⟨regOdd, fun j => ?_⟩
          have jBound := j.isLt
          change j.val < nlo + nhi at jBound
          change afterHi.getMem (Half.addr j.val) = _
          rw [memHi]
          by_cases hj : j.val < nlo
          · rw [if_neg (by
              rintro ⟨k, hk, same⟩
              exact Half.addr_injective_small (by omega) (by omega) (by omega) same)]
            change afterLo.getMem (Half.addr j.val) = _
            rw [memLo, if_pos ⟨j.val, hj, by rw [Nat.zero_add]⟩,
              Half.addr_toNat _ (by omega), Half.addr_toNat _ (by omega)]
            rw [show (0x2320 + 8 * j.val - (0x2320 + 8 * 0)) / 8 = j.val by omega]
            rw [extractDigit, if_pos (show j.val < htLLo layer from hj)]
          · rw [if_pos ⟨j.val - nlo, by omega, by rw [show nlo + (j.val - nlo) = j.val by omega]⟩,
              Half.addr_toNat _ (by omega), Half.addr_toNat _ (by omega)]
            rw [show (0x2320 + 8 * j.val - (0x2320 + 8 * nlo)) / 8 = j.val - nlo by omega]
            rw [extractDigit, if_neg (show ¬ j.val < htLLo layer from hj)]
        · have failed : ¬ wotsAccept layer lo hi = true := fun eq => hodd ((wotsAccept_iff _ _ _).mp eq).2
          have all := ((((((lBranch.trans hBranch).trans pre).trans pathLo).trans prepHi).trans pathHi).trans stSum).trans stOdd
          exact ⟨_, _, co, by omega, by omega, all, (coPc.trans (if_neg hodd)).trans (if_neg failed).symm,
            framePre.trans (sumFrame.trans oddFrame), fun h => (failed h).elim⟩
      · have failed : ¬ wotsAccept layer lo hi = true := fun eq => hsum ((wotsAccept_iff _ _ _).mp eq).1.2
        have all := (((((lBranch.trans hBranch).trans pre).trans pathLo).trans prepHi).trans pathHi).trans stSum
        exact ⟨_, _, cs, by omega, by omega, all, (csPc.trans (if_neg hsum)).trans (if_neg failed).symm,
          framePre.trans sumFrame, fun h => (failed h).elim⟩
    · have failed : ¬ wotsAccept layer lo hi = true := fun eq => hhi ((wotsAccept_iff _ _ _).mp eq).1.1.2
      exact ⟨2, 2, mid, by decide, by decide, lBranch.trans hBranch,
        (hPc.trans (if_neg hhi)).trans (if_neg failed).symm, frameMid, fun h => (failed h).elim⟩
  · have failed : ¬ wotsAccept layer lo hi = true := fun eq => hlo ((wotsAccept_iff _ _ _).mp eq).1.1.1
    exact ⟨1, 1, b, by decide, by decide, lBranch,
      (lPc.trans (if_neg hlo)).trans (if_neg failed).symm, frameB, fun h => (failed h).elim⟩

theorem wotsLoMask_shift (w : Word) : (w <<< (1 : Nat)) >>> (1 : Nat) = wotsLoMask w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold wotsLoMask
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  by_cases h63 : i < 63
  · have hmask : (0x7fffffffffffffff#64 : Word).getLsbD i = true := by
      rw [show (0x7fffffffffffffff#64 : Word) = (BitVec.allOnes 63).setWidth 64 by decide,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [h63, hi]
    simp [h63, hi, hmask, show 1 + i < 64 by omega]
  · have hi63 : i = 63 := by omega
    subst hi63
    simp [show (0x7fffffffffffffff#64 : Word).getLsbD 63 = false from rfl]

theorem guard2_ne3 (ans : BitVec 256) :
    ((ans.extractLsb' 128 64 &&& 3#64) == 3#64) = decide (ans.extractLsb' 128 2 = 3#2) := by
  have heq : (ans.extractLsb' 128 64 &&& 3#64) = (ans.extractLsb' 128 2).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases h2 : i < 2
    · interval_cases i <;> simp
    · have h3 : (3#64 : Word).getLsbD i = false := by
        rw [show (3#64 : Word) = (3#2).setWidth 64 from rfl, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_of_ge (3#2) i (by omega)]
        simp
      simp [h2, h3]
  rw [heq]
  have hinj : ((ans.extractLsb' 128 2).setWidth 64 = (3#64 : Word)) ↔ (ans.extractLsb' 128 2 = 3#2) := by
    rw [show (3#64 : Word) = (3#2).setWidth 64 from rfl]
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth] at ht
      have h1 : (ans.extractLsb' 128 2).toNat < 2 ^ 64 := lt_trans (ans.extractLsb' 128 2).isLt (by decide)
      rwa [Nat.mod_eq_of_lt h1] at ht
    · intro h; rw [h]
  by_cases h : ans.extractLsb' 128 2 = 3#2
  · rw [decide_eq_true h, beq_iff_eq]; exact hinj.mpr h
  · rw [decide_eq_false h, beq_eq_false_iff_ne]; intro he; exact h (hinj.mp he)

end ShrincsGolfCandidate.V3.VerifyDigits

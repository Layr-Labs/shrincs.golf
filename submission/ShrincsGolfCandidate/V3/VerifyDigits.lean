import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.VerifyDigits

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Digits
open BigOperators

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

inductive Half where
  | low | high
  deriving DecidableEq

namespace Half

def headPc : Half → Word
  | .low => 0x1b8c
  | .high => 0x1bb4

def bodyPc : Half → Word
  | .low => 0x1b90
  | .high => 0x1bb8

def donePc : Half → Word
  | .low => 0x1bac
  | .high => 0x1bd4

def countReg : Half → Reg
  | .low => .x21
  | .high => .x22

shrincs_block lowBranch := symRunAux {} (Images.verifyCode.drop 739) 0x1b8c 1 SymState.init
shrincs_block highBranch := symRunAux {} (Images.verifyCode.drop 749) 0x1bb4 1 SymState.init
shrincs_block lowBody := pathRun {} image 0x1b8c 8 0x1b90 SymState.init
shrincs_block highBody := pathRun {} image 0x1bb4 8 0x1bb8 SymState.init

private def branchResult : Half → Result
  | .low => lowBranch.res
  | .high => highBranch.res

private def bodyResult : Half → Result
  | .low => lowBody.res
  | .high => highBody.res

def addr (j : Nat) : Word := BitVec.ofNat 64 (0x2320 + 8 * j)

structure Head (m : Half) (s : MachineState) (w count j pos sum : Nat) (value : Word) : Prop where
  pc : s.pc = m.headPc
  radix : s.getReg .x19 = BitVec.ofNat 64 w
  limit : s.getReg m.countReg = BitVec.ofNat 64 count
  index : s.getReg .x7 = BitVec.ofNat 64 j
  ptr : s.getReg .x28 = addr pos
  accum : s.getReg .x29 = BitVec.ofNat 64 sum
  value : s.getReg .x6 = value

private theorem branchPath (m : Half) (s : MachineState) (hp : s.pc = m.headPc) :
    Steps image s 1 1 (m.branchResult.toState s) := by
  cases m
  · exact block_steps lowBranch (codeAt_drop image 0x1b8c 739 rfl (by decide)) trivial (init_entry s hp)
  · exact block_steps highBranch (codeAt_drop image 0x1bb4 749 rfl (by decide)) trivial (init_entry s hp)

private theorem branchPc (m : Half) {s : MachineState} {w count j pos sum : Nat} {value : Word}
    (st : m.Head s w count j pos sum value) (hc : count ≤ 11) (hj : j ≤ count) :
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

def frameRegs : List Reg := [.x3, .x8, .x9, .x14, .x15, .x18, .x19, .x20, .x21, .x22,
    .x23, .x24, .x25, .x26, .x27, .x31]

private theorem amount {w : Nat} (hw : 0 < w) (hb : w ≤ 66) (v : Word) :
    rv64_remu v (BitVec.ofNat 64 w) = BitVec.ofNat 64 (v.toNat % w) := by
  have fit : v.toNat % w < 2 ^ 64 := (Nat.mod_lt v.toNat hw).trans (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [wordRem_toNat _ _ hw (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

private theorem quotient {w : Nat} (hw : 0 < w) (hb : w ≤ 66) (v : Word) :
    rv64_divu v (BitVec.ofNat 64 w) = BitVec.ofNat 64 (v.toNat / w) := by
  apply BitVec.eq_of_toNat_eq
  rw [wordDiv_toNat _ _ hw (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt v.isLt)]

private theorem digit_step (m : Half) {s : MachineState} {w count j pos sum : Nat} {value : Word}
    (st : m.Head s w count j pos sum value) (hw : 0 < w) (hb : w ≤ 66)
    (hc : count ≤ 11) (hj : j < count) (hp : pos < 22) :
    ∃ t, Steps image s 8 14 t ∧
      m.Head t w count (j + 1) (pos + 1) (sum + value.toNat % w) (BitVec.ofNat 64 (value.toNat / w)) ∧
      (∀ r ∈ frameRegs, t.getReg r = s.getReg r) ∧
      ∀ a : Word, t.getMem a =
        if a = addr pos then BitVec.ofNat 64 (value.toNat % w) else s.getMem a := by
  let b := m.branchResult.toState s
  let t := m.bodyResult.toState b
  have pc := (branchPc m st hc hj.le).trans (if_pos hj)
  have stPath : Steps image b 7 13 t := by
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
  · refine ⟨by cases m <;> rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases m <;> exact st.radix
    · cases m <;> exact st.limit
    · have eq : t.getReg .x7 = s.getReg .x7 + BitVec.ofNat 64 1 := by cases m <;> rfl
      rw [eq, st.index, ofNat64_add]
    · have eq : t.getReg .x28 = s.getReg .x28 + BitVec.ofNat 64 8 := by cases m <;> rfl
      rw [eq, st.ptr, addr_next]
    · have eq : t.getReg .x29 = s.getReg .x29 + rv64_remu (s.getReg .x6) (s.getReg .x19) := by
        cases m <;> rfl
      rw [eq, st.accum, rem, ofNat64_add]
    · have eq : t.getReg .x6 = rv64_divu (s.getReg .x6) (s.getReg .x19) := by cases m <;> rfl
      rw [eq, st.value, st.radix, quotient hw hb]
  · intro r hr
    simp only [frameRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    cases m <;>
      rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r <;> rfl
  · intro a
    have eq : t.getMem a = if a = s.getReg .x28 then rv64_remu (s.getReg .x6) (s.getReg .x19)
        else s.getMem a := by
      cases m <;> simp only [t, bodyResult, lowBody.res, highBody.res, Result.toState_getMem,
        memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero] <;> rfl
    rw [eq, st.ptr, rem]

/-- A base-w decoding loop writes consecutive digits and adds their sum to the
incoming accumulator. The two halves have identical arithmetic. -/
theorem digits_path (m : Half) (s : MachineState) (w count pos sum : Nat) (value : Word)
    (st : m.Head s w count 0 pos sum value) (hw : 0 < w) (hb : w ≤ 66)
    (hc : count ≤ 11) (hpos : pos + count ≤ 22) :
    ∃ t, Steps image s (8 * count + 1) (14 * count + 1) t ∧ t.pc = m.donePc ∧
      t.getReg .x28 = addr (pos + count) ∧
      t.getReg .x29 = BitVec.ofNat 64 (sum + ∑ j ∈ Finset.range count, baseWDigit w value.toNat j) ∧
      (∀ r ∈ frameRegs, t.getReg r = s.getReg r) ∧
      ∀ a : Word, t.getMem a =
        if ∃ j < count, a = addr (pos + j) then
          BitVec.ofNat 64 (baseWDigit w value.toNat ((a.toNat - (addr pos).toNat) / 8))
        else s.getMem a := by
  have loop (j : Nat) (hj : j ≤ count) :
      ∃ t, Steps image s (8 * j) (14 * j) t ∧
        m.Head t w count j (pos + j) (sum + ∑ k ∈ Finset.range j, baseWDigit w value.toNat k)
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
  refine ⟨t, steps.trans jump, pc, ?_, ?_, ?_, ?_⟩
  · cases m <;> exact head.ptr
  · cases m <;> exact head.accum
  · intro r hr
    have same : t.getReg r = b.getReg r := by cases m <;> cases r <;> rfl
    exact same.trans (regs r hr)
  · intro a
    have same : t.getMem a = b.getMem a := by cases m <;> rfl
    exact same.trans (mem a)

end Half

shrincs_block loLimitBranch := symRunAux {} (Images.verifyCode.drop 722) 0x1b48 2 SymState.init
shrincs_block hiLimitBranch := symRunAux {} (Images.verifyCode.drop 724) 0x1b50 1 SymState.init
shrincs_block tritBranch := symRunAux {} (Images.verifyCode.drop 725) 0x1b54 9 (pin SymState.init .x3 0x2200)
shrincs_block startLow := pathRun {} image 0x1b8c 7 0x1b78 (pin SymState.init .x3 0x2200)
shrincs_block startHigh := pathRun {} image 0x1bb4 3 0x1bac SymState.init
shrincs_block checkSum := symRunAux {} (Images.verifyCode.drop 757) 0x1bd4 1 SymState.init
shrincs_block checkSumOk := pathRun {} image 0x1bf4 2 0x1bd8 SymState.init

structure DigitCheckHead (s : MachineState) (layer : Fin 4) (w0 w1 w2 w3 : Word) : Prop where
  pc : s.pc = 0x1b48
  dst : s.getReg .x3 = 0x2200
  lowValue : s.getReg .x14 = w0
  highValue : s.getReg .x15 = w1
  w2Mem : s.getMem 0x2210 = w2
  w3Mem : s.getMem 0x2218 = w3
  radix : s.getReg .x19 = BitVec.ofNat 64 (htW layer)
  lowCount : s.getReg .x21 = BitVec.ofNat 64 (htLLo layer)
  highCount : s.getReg .x22 = BitVec.ofNat 64 (htLHi layer)
  lowLimit : s.getReg .x23 = BitVec.ofNat 64 (htLimLo layer)
  highLimit : s.getReg .x24 = BitVec.ofNat 64 (htLimHi layer)
  sumLimit : s.getReg .x25 = BitVec.ofNat 64 (htTargetSum layer)

private theorem lowCount_le (l : Fin 4) : htLLo l ≤ 11 := by fin_cases l <;> decide
private theorem highCount_le (l : Fin 4) : htLHi l ≤ 11 := by fin_cases l <;> decide
private theorem radix_le (l : Fin 4) : htW l ≤ 66 := by fin_cases l <;> decide

private theorem wotsAccept_iff (layer : Fin 4) (w0 w1 w2 w3 : Word) :
    wotsAccept layer w0 w1 w2 w3 = true ↔
      ((w0.toNat < 4 * htLimLo layer ∧ w1.toNat < htLimHi layer) ∧ wotsTritOk w2 w3 = true) ∧
        digitSum layer w0 w1 = htTargetSum layer := by
  dsimp only [wotsAccept, wotsAccept4Pair]
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq]
  tauto

private theorem digitSum_parts (layer : Fin 4) (w0 w1 : Word) :
    digitSum layer w0 w1 =
      (∑ j ∈ Finset.range (htLLo layer), baseWDigit (htW layer) (w0.toNat % htLimLo layer) j) +
      (∑ j ∈ Finset.range (htLHi layer), baseWDigit (htW layer) w1.toNat j) := by
  let f (j : Nat) :=
    if j < htLLo layer then baseWDigit (htW layer) (w0.toNat % htLimLo layer) j
    else baseWDigit (htW layer) w1.toNat (j - htLLo layer)
  change (∑ j : Fin (htLLo layer + htLHi layer), f j.val) = _
  rw [Fin.sum_univ_eq_sum_range f, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    exact if_pos (Finset.mem_range.mp hj)
  · apply Finset.sum_congr rfl
    intro j _
    unfold f
    rw [if_neg (by omega), Nat.add_sub_cancel_left]

private theorem digitSum_small (layer : Fin 4) (w0 w1 : Word) :
    digitSum layer w0 w1 ≤ 22 * 66 := by
  unfold digitSum
  have bound : (∑ _ : Fin (htL layer), (66 : Nat)) = htL layer * 66 := by simp
  calc
    _ ≤ ∑ _ : Fin (htL layer), (66 : Nat) := by
      exact Finset.sum_le_sum (fun j _ => (extractDigit_lt_w layer w0 w1 j).le.trans (radix_le layer))
    _ = htL layer * 66 := bound
    _ ≤ 22 * 66 := by have := htL_le_22 layer; omega

private theorem target_small (layer : Fin 4) : htTargetSum layer < 2 ^ 64 := by fin_cases layer <;> decide

def checkFrameRegs : List Reg := [.x3, .x8, .x9, .x15, .x18, .x19, .x20, .x21, .x22,
    .x23, .x24, .x25, .x26, .x27, .x31]

def CheckFrame (s t : MachineState) : Prop :=
  (∀ r ∈ checkFrameRegs, t.getReg r = s.getReg r) ∧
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

theorem digits_check {s : MachineState} {layer : Fin 4} {w0 w1 w2 w3 : Word}
    (st : DigitCheckHead s layer w0 w1 w2 w3) :
    ∃ k c t, k ≤ 200 ∧ c ≤ 344 ∧ Steps image s k c t ∧
      t.pc = (if wotsAccept layer w0 w1 w2 w3 then 0x1bf4 else 0x1bdc) ∧ CheckFrame s t ∧
      (wotsAccept layer w0 w1 w2 w3 = true → ∀ j : Fin (htL layer),
        t.getMem (Half.addr j.val) = BitVec.ofNat 64 (extractDigit layer w0 w1 j)) := by
  let b := loLimitBranch.res.toState s
  have lBranch : Steps image s 2 2 b := block_steps loLimitBranch
    (codeAt_drop image 0x1b48 722 rfl (by decide)) trivial (init_entry s st.pc)
  have lPc : b.pc = if w0.toNat < 4 * htLimLo layer then 0x1b50 else 0x1bdc := by
    change (if !BitVec.ult (s.getReg .x14) (s.getReg .x23 <<< (2 : Nat)) then (0x1bdc : Word) else 0x1b50) = _
    rw [st.lowValue, st.lowLimit, wordShl, show htLimLo layer * 2 ^ 2 = 4 * htLimLo layer by omega]
    have hlim : (BitVec.ofNat 64 (4 * htLimLo layer)).toNat = 4 * htLimLo layer :=
      Nat.mod_eq_of_lt (htLimLo4_lt layer)
    change (if !decide (w0.toNat < (BitVec.ofNat 64 (4 * htLimLo layer)).toNat) then
      (0x1bdc : Word) else 0x1b50) = _
    rw [hlim]
    by_cases h : w0.toNat < 4 * htLimLo layer <;> simp [h]
  have frameB : CheckFrame s b := ⟨fun r hr => by
    simp only [checkFrameRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r <;> rfl,
    fun _ _ => rfl⟩
  by_cases hlo : w0.toNat < 4 * htLimLo layer
  · let mid := hiLimitBranch.res.toState b
    have hBranch : Steps image b 1 1 mid := block_steps hiLimitBranch
      (codeAt_drop image 0x1b50 724 rfl (by decide)) trivial (init_entry b (lPc.trans (if_pos hlo)))
    have hPc : mid.pc = if w1.toNat < htLimHi layer then 0x1b54 else 0x1bdc := by
      change (if !BitVec.ult (s.getReg .x15) (s.getReg .x24) then (0x1bdc : Word) else 0x1b54) = _
      rw [st.highValue, st.highLimit]
      have hlim : (BitVec.ofNat 64 (htLimHi layer)).toNat = htLimHi layer := Nat.mod_eq_of_lt (htLimHi_lt layer)
      change (if !decide (w1.toNat < (BitVec.ofNat 64 (htLimHi layer)).toNat) then
        (0x1bdc : Word) else 0x1b54) = _
      rw [hlim]
      by_cases h : w1.toNat < htLimHi layer <;> simp [h]
    have frameMid : CheckFrame s mid := frameB.trans ⟨fun r _ => by cases r <;> rfl, fun _ _ => rfl⟩
    by_cases hhi : w1.toNat < htLimHi layer
    · let mid2 := tritBranch.res.toState mid
      have dstMid : mid.getReg .x3 = 0x2200 := (frameMid.1 .x3 (by decide)).trans st.dst
      have tBranch : Steps image mid 9 18 mid2 := block_steps tritBranch
        (codeAt_drop image 0x1b54 725 rfl (by decide)) trivial
        (pin_entry (init_entry mid (hPc.trans (if_pos hhi))) dstMid)
      have tPc : mid2.pc = if wotsTritOk w2 w3 then 0x1b78 else 0x1bdc := by
        have hw2 : mid.getMem 0x2210#64 = w2 := (frameMid.2 0x2210 (by decide)).trans st.w2Mem
        have hw3 : mid.getMem 0x2218#64 = w3 := (frameMid.2 0x2218 (by decide)).trans st.w3Mem
        have htrit :
            (rv64_remu (rv64_remu (mid.getMem 0x2210#64) 3#64 +
              rv64_remu (mid.getMem 0x2218#64) 3#64) 3#64).toNat =
              (w2.toNat % 3 + w3.toNat % 3) % 3 := by
          rw [hw2, hw3, wordRem_toNat _ 3 (by decide) (by decide), BitVec.toNat_add,
            wordRem_toNat _ 3 (by decide) (by decide), wordRem_toNat _ 3 (by decide) (by decide)]
          have h1 : w2.toNat % 3 < 3 := Nat.mod_lt _ (by decide)
          have h2 : w3.toNat % 3 < 3 := Nat.mod_lt _ (by decide)
          rw [Nat.mod_eq_of_lt (by omega : w2.toNat % 3 + w3.toNat % 3 < 2 ^ 64)]
        change (if rv64_remu (rv64_remu (mid.getMem 0x2210#64) 3#64 +
            rv64_remu (mid.getMem 0x2218#64) 3#64) 3#64 !=
            1#64 then (0x1bdc : Word) else 0x1b78) = _
        by_cases h : wotsTritOk w2 w3 = true
        · have heq1 : (w2.toNat % 3 + w3.toNat % 3) % 3 = 1 := by simpa [wotsTritOk] using h
          have heq : rv64_remu (rv64_remu (mid.getMem 0x2210#64) 3#64 +
              rv64_remu (mid.getMem 0x2218#64) 3#64) 3#64 = 1#64 :=
            BitVec.eq_of_toNat_eq (htrit.trans heq1)
          simp [h, heq]
        · have hne1 : (w2.toNat % 3 + w3.toNat % 3) % 3 ≠ 1 := by simpa [wotsTritOk] using h
          have hne : rv64_remu (rv64_remu (mid.getMem 0x2210#64) 3#64 +
              rv64_remu (mid.getMem 0x2218#64) 3#64) 3#64 ≠ 1#64 := by
            intro eq
            apply hne1
            exact htrit.symm.trans (congrArg BitVec.toNat eq)
          simp [h, hne]
      have frameMid2 : CheckFrame s mid2 := frameMid.trans ⟨fun r hr => by
        simp only [checkFrameRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r
        · exact dstMid.symm
        all_goals rfl,
        fun _ _ => rfl⟩
      by_cases htrit : wotsTritOk w2 w3 = true
      · let start := startLow.res.toState mid2
        have pre : Steps image mid2 5 8 start := path_steps startLow trivial
          (pin_entry (init_entry mid2 (tPc.trans (if_pos htrit))) ((frameMid2.1 .x3 (by decide)).trans st.dst))
        have w0Mod : start.getReg .x6 = BitVec.ofNat 64 (w0.toNat % htLimLo layer) := by
          change rv64_remu (mid2.getReg .x14) (mid2.getReg .x23) = _
          have hx14 : mid2.getReg .x14 = w0 := by
            have e1 : mid2.getReg .x14 = mid.getReg .x14 := rfl
            have e2 : mid.getReg .x14 = b.getReg .x14 := rfl
            have e3 : b.getReg .x14 = s.getReg .x14 := rfl
            exact e1.trans (e2.trans (e3.trans st.lowValue))
          have hx23 : mid2.getReg .x23 = BitVec.ofNat 64 (htLimLo layer) :=
            (frameMid2.1 .x23 (by decide)).trans st.lowLimit
          rw [hx14, hx23]
          apply BitVec.eq_of_toNat_eq
          rw [wordRem_toNat _ _ (htLimLo_pos layer) (htLimLo_lt layer), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt ((Nat.mod_lt _ (htLimLo_pos layer)).trans (htLimLo_lt layer))]
        have head : Half.Head .low start (htW layer) (htLLo layer) 0 0 0 (BitVec.ofNat 64 (w0.toNat % htLimLo layer)) :=
          ⟨rfl, (frameMid2.1 .x19 (by decide)).trans st.radix,
            (frameMid2.1 .x21 (by decide)).trans st.lowCount, rfl, rfl, rfl, w0Mod⟩
        have frameStart : CheckFrame s start := frameMid2.trans ⟨fun r hr => by
          simp only [checkFrameRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r <;> rfl,
          fun _ _ => rfl⟩
        let nlo := htLLo layer
        let nhi := htLHi layer
        let w := htW layer
        let slo := ∑ j ∈ Finset.range nlo, baseWDigit w (w0.toNat % htLimLo layer) j
        have w0ModToNat : (BitVec.ofNat 64 (w0.toNat % htLimLo layer)).toNat = w0.toNat % htLimLo layer :=
          Nat.mod_eq_of_lt ((Nat.mod_lt _ (htLimLo_pos layer)).trans (htLimLo_lt layer))
        have blo := lowCount_le layer
        have bhi := highCount_le layer
        have bw := radix_le layer
        obtain ⟨afterLo, pathLo, nextLo, ptrLo, sumLo, regsLo, memLo⟩ :=
          Half.digits_path .low start w nlo 0 0 (BitVec.ofNat 64 (w0.toNat % htLimLo layer)) head (htW_pos layer) bw blo (by omega)
        rw [w0ModToNat] at sumLo memLo
        have loFrame : CheckFrame start afterLo := ⟨fun r hr => regsLo r (by
          simp only [checkFrameRegs, Half.frameRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]),
          fun a out => by rw [memLo, if_neg (digitOutside a 0 nlo (by omega) out)]⟩
        let startHi := startHigh.res.toState afterLo
        have prepHi : Steps image afterLo 2 2 startHi := path_steps startHigh trivial (init_entry afterLo nextLo)
        have frHi : CheckFrame afterLo startHi := ⟨fun r hr => by
          simp only [checkFrameRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r <;> rfl,
          fun _ _ => rfl⟩
        have headHi : Half.Head .high startHi w nhi 0 nlo slo w1 :=
          ⟨rfl, (regsLo .x19 (by decide)).trans ((frameStart.1 .x19 (by decide)).trans st.radix),
            (regsLo .x22 (by decide)).trans ((frameStart.1 .x22 (by decide)).trans st.highCount), rfl, by
              change afterLo.getReg .x28 = Half.addr nlo
              simpa only [Nat.zero_add] using ptrLo,
            by
              change afterLo.getReg .x29 = BitVec.ofNat 64 slo
              simpa only [Nat.zero_add] using sumLo,
            (regsLo .x15 (by decide)).trans ((frameMid2.1 .x15 (by decide)).trans st.highValue)⟩
        obtain ⟨afterHi, pathHi, nextHi, _, sumHi, regsHi, memHi⟩ :=
          Half.digits_path .high startHi w nhi nlo slo w1 headHi (htW_pos layer) bw bhi (by omega)
        have hiFrame : CheckFrame startHi afterHi := ⟨fun r hr => regsHi r (by
          simp only [checkFrameRegs, Half.frameRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]),
          fun a out => by rw [memHi, if_neg (digitOutside a nlo nhi (by omega) out)]⟩
        let t0 := checkSum.res.toState afterHi
        have final : Steps image afterHi 1 1 t0 := block_steps checkSum
          (codeAt_drop image 0x1bd4 757 rfl (by decide)) trivial (init_entry afterHi nextHi)
        have beforeCheck := ((((((lBranch.trans hBranch).trans tBranch).trans pre).trans pathLo).trans prepHi).trans pathHi).trans final
        have finFrame : CheckFrame afterHi t0 := ⟨fun r _ => by cases r <;> rfl, fun _ _ => rfl⟩
        have frame0 := frameStart.trans (loFrame.trans (frHi.trans (hiFrame.trans finFrame)))
        have reg : afterHi.getReg .x29 = BitVec.ofNat 64 (digitSum layer w0 w1) := by
          rw [sumHi, digitSum_parts]
        have target : afterHi.getReg .x25 = BitVec.ofNat 64 (htTargetSum layer) :=
          ((frameStart.trans (loFrame.trans (frHi.trans hiFrame))).1 .x25 (by decide)).trans st.sumLimit
        have t0Pc : t0.pc = if afterHi.getReg .x29 == afterHi.getReg .x25 then 0x1bd8 else 0x1bdc := by
          change (if afterHi.getReg .x29 != afterHi.getReg .x25 then (0x1bdc : Word) else 0x1bd8) = _
          by_cases heq : afterHi.getReg .x29 = afterHi.getReg .x25 <;> simp [heq]
        by_cases hit : digitSum layer w0 w1 = htTargetSum layer
        · have heq : afterHi.getReg .x29 = afterHi.getReg .x25 := by rw [reg, target, hit]
          let t := checkSumOk.res.toState t0
          have okStep : Steps image t0 1 1 t := path_steps checkSumOk trivial
            (init_entry t0 (t0Pc.trans (by simp [heq])))
          have all := beforeCheck.trans okStep
          have okFrame : CheckFrame t0 t := ⟨fun r _ => by cases r <;> rfl, fun _ _ => rfl⟩
          refine ⟨_, _, t, by omega, by omega, all, ?_, frame0.trans okFrame, ?_⟩
          · rw [if_pos ((wotsAccept_iff _ _ _ _ _).mpr ⟨⟨⟨hlo, hhi⟩, htrit⟩, hit⟩)]
            rfl
          · intro _ j
            have jBound := j.isLt
            change j.val < nlo + nhi at jBound
            have sameMem : t.getMem (Half.addr j.val) = afterHi.getMem (Half.addr j.val) := rfl
            rw [sameMem, memHi]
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
        · have hb : ¬ wotsAccept layer w0 w1 w2 w3 = true := fun h => hit ((wotsAccept_iff _ _ _ _ _).mp h).2
          have size := digitSum_small layer w0 w1
          have ne := ofNat64_ne (by omega : digitSum layer w0 w1 < 2 ^ 64) (target_small layer) hit
          have hne : afterHi.getReg .x29 ≠ afterHi.getReg .x25 := by rw [reg, target]; exact ne
          refine ⟨_, _, t0, by omega, by omega, beforeCheck, ?_, frame0, fun h => (hb h).elim⟩
          rw [if_neg hb, t0Pc]
          simp [hne]
      · have failed : ¬ wotsAccept layer w0 w1 w2 w3 = true := fun eq => htrit ((wotsAccept_iff _ _ _ _ _).mp eq).1.2
        exact ⟨12, 21, mid2, by decide, by decide, (lBranch.trans hBranch).trans tBranch,
          (tPc.trans (if_neg htrit)).trans (if_neg failed).symm, frameMid2, fun h => (failed h).elim⟩
    · have failed : ¬ wotsAccept layer w0 w1 w2 w3 = true := fun eq => hhi ((wotsAccept_iff _ _ _ _ _).mp eq).1.1.2
      exact ⟨3, 3, mid, by decide, by decide, lBranch.trans hBranch,
        (hPc.trans (if_neg hhi)).trans (if_neg failed).symm, frameMid, fun h => (failed h).elim⟩
  · have failed : ¬ wotsAccept layer w0 w1 w2 w3 = true := fun eq => hlo ((wotsAccept_iff _ _ _ _ _).mp eq).1.1.1
    exact ⟨2, 2, b, by decide, by decide, lBranch,
      (lPc.trans (if_neg hlo)).trans (if_neg failed).symm, frameB, fun h => (failed h).elim⟩

end ShrincsGolfCandidate.V3.VerifyDigits

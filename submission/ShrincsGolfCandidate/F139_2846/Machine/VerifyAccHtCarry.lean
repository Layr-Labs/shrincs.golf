import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankGate
import ShrincsGolfCandidate.F139_2846.Machine.VerifyStart
import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCarry

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTopWords
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (rv64_remu_toNat)
open private data_word from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankGate

set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

theorem mul_words (n m : Nat) (hm : m < 2 ^ 64) :
    lo (n * m) = lo n * lo m ∧
    hi (n * m) = rv64_mulhu (lo n) (lo m) + hi n * lo m := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, Nat.mul_mod_mod, Nat.mod_mul_mod]
  · have hh : rv64_mulhu (lo n) (lo m) = lo (n % 2 ^ 64 * m / 2 ^ 64) := by
      unfold rv64_mulhu
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega : m < 2 ^ 128),
        Nat.mod_eq_of_lt (by omega : n % 2 ^ 64 < 2 ^ 128)]
      have hb : n % 2 ^ 64 * m < 2 ^ 128 := by
        have h := Nat.mul_lt_mul_of_lt_of_le (Nat.mod_lt n (by decide : 0 < 2 ^ 64))
          (Nat.le_of_lt hm) (by decide : 0 < 2 ^ 64)
        exact h
      rw [Nat.mod_eq_of_lt hb]
    have he : n * m / 2 ^ 64 = n % 2 ^ 64 * m / 2 ^ 64 + n / 2 ^ 64 * m := by
      have hsplit : n * m = 2 ^ 64 * (n / 2 ^ 64 * m) + n % 2 ^ 64 * m := calc
        n * m = (n % 2 ^ 64 + 2 ^ 64 * (n / 2 ^ 64)) * m :=
          congrArg (· * m) (Nat.mod_add_div n (2 ^ 64)).symm
        _ = _ := by ring
      rw [hsplit, Nat.mul_add_div (by decide : 0 < 2 ^ 64), Nat.add_comm]
    rw [hh]
    change lo (n * m / 2 ^ 64) = _
    rw [he, lo_add, (show lo (n / 2 ^ 64 * m) = hi n * lo m from by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, Nat.mul_mod_mod, Nat.mod_mul_mod])]

private abbrev stack := VerifyStart.stack
abbrev carrySlot : Word := stack + 40#64
abbrev qAddress (l : Fin 4) : Word := lo (0x2f20 + 16 * l.val)
abbrev tAddress (l : Fin 4) : Word := lo (0xfdefb8 + 8 * l.val)

private theorem tWord (s : MachineState) (h : RodataAt verifyImage s) (l : Fin 4) :
    s.getMem (tAddress l) = lo (htT l) := by
  rw [data_word s h (0xfdefb8 + 8 * l.val) (by omega) (by omega) (by have := l.isLt; omega)]
  fin_cases l <;> decide

private def seed : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c stack) }
shrincs_block block := symRunAux {} verify_block_11f4 0x11f4#64 22 seed

private theorem seed_eq (s : MachineState) (hpc : s.pc = 0x11f4#64) (hsp : s.getReg .x2 = stack) :
    seed.toState s 0x11f4#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

abbrev regs : List Reg := [.x2, .x8, .x12, .x15, .x16, .x17, .x5]
abbrev ranges : List (Nat × Nat) := [(carrySlot.toNat, carrySlot.toNat + 8)]

/-- Splice the recovered payload into the first authentication sibling and
    reject exactly when it falls outside the node range. -/
theorem run (s : MachineState) (l : Fin 4) (q : Fin (qAuthCap l)) (a : BitVec 256)
    (hpc : s.pc = 0x11f4#64) (hsp : s.getReg .x2 = stack)
    (h13 : s.getReg .x13 = lo (16 * l.val)) (h16 : s.getReg .x16 = lo (8 * l.val))
    (ha : s.getReg .x12 = a.extractLsb' 128 64)
    (hq0 : s.getMem (qAddress l) = lo q.val)
    (hq1 : s.getMem (qAddress l + 8#64) = hi q.val)
    (hro : RodataAt verifyImage s) :
    ∃ t, Steps verifyImage s 21 33 t ∧
      t.pc = (if (carrySplice l q (wotsPayload l a)).isSome then 0x1248#64 else 0x1418#64) ∧
      (∀ node, carrySplice l q (wotsPayload l a) = some node →
        t.getMem carrySlot = (packNodeM node).1 ∧ t.getReg .x8 = (packNodeM node).2) ∧
      t.getReg .x2 = stack ∧ RegsPreserved regs s t ∧ MemEqOutside ranges s t := by
  let t := block.res.toState s
  have hoff0 : s.getReg .x13 + 0x2f20#64 = qAddress l := by
    rw [h13]
    fin_cases l <;> rfl
  have hoff1 : s.getReg .x13 + 0x2f28#64 = qAddress l + 8#64 := by
    rw [h13]
    fin_cases l <;> rfl
  have hofft : s.getReg .x16 + 0xfdefb8#64 = tAddress l := by
    rw [h16]
    fin_cases l <;> rfl
  have ho : ∀ o ∈ block.res.st.obl, o.holds s := by
    fin_cases l <;> simp [block.res, Oblig.holds, E.eval, Addr.eval, h13, h16] <;> decide
  have hs := (symRunAux_sound {} verifyImage s verify_block_11f4 0x11f4#64 22 seed block.res
    block codeAt_verify_block_11f4 ho).1
  rw [seed_eq s hpc hsp] at hs
  let m := htT l
  let p := wotsPayload l a
  let n := carryNat l q p
  let modWord := s.getMem (s.getReg .x16 + 0xfdefb8#64)
  let aWord := s.getReg .x12
  let qlo := s.getMem (s.getReg .x13 + 0x2f20#64)
  let qhi := s.getMem (s.getReg .x13 + 0x2f28#64)
  have hM : modWord = lo m := by
    change s.getMem (s.getReg .x16 + 0xfdefb8#64) = _
    rw [hofft, tWord s hro]
  have hQ0 : qlo = lo q.val := by
    change s.getMem (s.getReg .x13 + 0x2f20#64) = _
    rw [hoff0]
    exact hq0
  have hQ1 : qhi = hi q.val := by
    change s.getMem (s.getReg .x13 + 0x2f28#64) = _
    rw [hoff1]
    exact hq1
  have hm : m < 2 ^ 64 := by fin_cases l <;> decide
  have hP : rv64_remu aWord modWord = lo p := by
    rw [hM, show aWord = a.extractLsb' 128 64 from ha]
    apply BitVec.eq_of_toNat_eq
    have hm' := bv_ofNat_toNat_of_lt hm
    rw [rv64_remu_toNat _ _ (by rw [hm']; exact (htT_pos l).ne'), hm']
    rw [bv_ofNat_toNat_of_lt ((wotsPayload_lt l a).trans hm)]
    rfl
  have hLow : t.getMem carrySlot = lo n := by
    change qlo * modWord + rv64_remu aWord modWord = _
    rw [hP, hQ0, hM, ← (mul_words q.val m hm).1, ← lo_add]
    rfl
  have hHigh : t.getReg .x8 = hi n := by
    change rv64_mulhu qlo modWord + qhi * modWord + lowCarry (qlo * modWord) (rv64_remu aWord modWord) = _
    rw [hP, hQ0, hQ1, hM, ← (mul_words q.val m hm).1, ← (mul_words q.val m hm).2,
      ← hi_add _ _ ((wotsPayload_lt l a).trans hm)]
    rfl
  have hn : n < 2 ^ 128 := by
    have hp := wotsPayload_lt l a
    have hq := q.isLt
    fin_cases l <;> simp only [n, p, carryNat, qAuthCap, M_A, htT] at * <;> omega
  have hLess : (hi n >>> 56).ult 139#64 = decide (n < M_A) := VerifyTopWords.valid n hn
  have hgate : (138#64 : Word).ult (hi n >>> 56) = !decide (n < M_A) := by
    rw [← hLess]
    cases hb : (hi n >>> 56).ult 139#64 with
    | false =>
      apply BitVec.ult_iff_toNat_lt.mpr
      have hn := fun h => Bool.false_ne_true (hb.symm.trans (BitVec.ult_iff_toNat_lt.mpr h))
      change ¬ (hi n >>> 56).toNat < 139 at hn
      change 138 < (hi n >>> 56).toNat
      omega
    | true =>
      apply Bool.eq_false_iff.mpr
      intro h
      have h₀ := BitVec.ult_iff_toNat_lt.mp hb
      have h₁ := BitVec.ult_iff_toNat_lt.mp h
      change (hi n >>> 56).toNat < 139 at h₀
      change 138 < (hi n >>> 56).toNat at h₁
      omega
  refine ⟨t, hs, ?_, ?_, rfl, SymState.regsPreserved (st := block.res.st) rfl s _, ?_⟩
  · change (if (138#64 : Word).ult (t.getReg .x8 >>> 56) then 0x1418#64 else 0x1248#64) = _
    rw [hHigh, hgate]
    by_cases h : n < M_A <;> simp [carrySplice, n, p, h] at *
  · intro node hnode
    change (if n < M_A then some (nodeMOfNat n) else none) = some node at hnode
    split at hnode
    · have h := Option.some.inj hnode
      subst node
      rw [node_words n (by assumption)]
      exact ⟨hLow, hHigh⟩
    · contradiction
  · apply SymState.memEqOutside s
    intro kv hk w hw
    have hr := hw (carrySlot.toNat, carrySlot.toNat + 8) (by simp)
    simp only [block.res, List.mem_singleton] at hk
    subst kv
    intro he
    rw [he] at hr
    simp only [Addr.eval] at hr
    exact (by decide : ¬ _) hr


end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCarry

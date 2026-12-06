import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsCall
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCompress

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsStore

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots (chainSlot)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev word := BitVec.ofNat 64
abbrev slot (i : Nat) : Word := word (0x11a0 + 8 * i)
abbrev ranges : List (Nat × Nat) := [(0x11a0, 0x1320)]
abbrev clobbers : List Reg := [.x10, .x11, .x12, .x13, .x14, .x18, .x24]

shrincs_block storeBlock := symRun {} verify_block_25cc 0x25cc#64 19

private theorem slot_addr (c j : Nat) (hc : c < 23) (hj : j ≤ 2) :
    (((word c <<< 1) + word j) <<< 32 >>> 29) + 0x1000#64 + 0x1a0#64 = slot (2 * c + j) := by
  have hShift : word c <<< 1 = word (2 * c) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_mul_mod]
    rw [Nat.mul_comm]
  have hWord : word (2 * c + j) <<< 32 >>> 29 = word (8 * (2 * c + j)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      bv_ofNat_toNat_of_lt (by omega : 2 * c + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (2 * c + j) * 2 ^ 32 < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : 8 * (2 * c + j) < 2 ^ 64)]
    omega
  rw [hShift, bv_ofNat_add, hWord, ← show word 0x1000 = 0x1000#64 from rfl,
    ← show word 0x1a0 = 0x1a0#64 from rfl, bv_ofNat_add, bv_ofNat_add]
  exact congrArg word (by omega)

private theorem slot_valid (i : Nat) (hi : i < 47) : accessValid (slot i) 8 = true := by
  apply accessValid_of_nat
  · rw [bv_ofNat_toNat_of_lt (by omega)]
    change _ ≤ 2 ^ 24
    omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]
    omega

/-- Save the two endpoint words and accumulate the remaining high bit. -/
theorem run (s : MachineState) (l : Fin 4) (c : Nat) (node : NodeC) (mask : Word)
    (hc : c < htL l) (hpc : s.pc = 0x25cc#64)
    (hsp : s.getReg .x2 = VerifyAccHtChain.stack) (h9 : s.getReg .x9 = 0x1000#64)
    (h18 : s.getReg .x18 = mask) (h24 : s.getReg .x24 = word c) (h25 : s.getReg .x25 = word (htL l))
    (hnode : SlotAt s VerifyAccHtChain.output node) :
    ∃ t, Steps verifyImage s 18 18 t ∧
      t.pc = (if c + 1 = htL l then 0x2614#64 else 0x257c#64) ∧ t.getReg .x24 = word (c + 1) ∧
      t.getReg .x18 = (word (nodeCBit120 node) <<< c) ||| mask ∧
      t.getMem (slot (2 * c + 1)) = (wotsSlotWords node).1 ∧
      t.getMem (slot (2 * c + 2)) = (wotsSlotWords node).2 ∧
      MemEqOutside ranges s t ∧ RegsPreserved clobbers s t ∧
      (∀ a, a ≠ slot (2 * c + 1) → a ≠ slot (2 * c + 2) → t.getMem a = s.getMem a) := by
  let t := storeBlock.res.toState s
  have hc' : c < 23 := hc.trans_le (htL_le_23 l)
  have he (j : Nat) (hj : j ≤ 2) :
      (((s.getReg .x24 <<< 1) + word j) <<< 32 >>> 29) + s.getReg .x9 + 0x1a0#64 =
        slot (2 * c + j) := by
    rw [h24, h9]
    exact slot_addr c j hc' hj
  have he₁ : (((s.getReg .x24 <<< 1) + 1#64) <<< 32 >>> 29) + s.getReg .x9 + 0x1a0#64 =
      slot (2 * c + 1) := he 1 (by decide)
  have he₂ : (((s.getReg .x24 <<< 1) + 2#64) <<< 32 >>> 29) + s.getReg .x9 + 0x1a0#64 =
      slot (2 * c + 2) := he 2 (by decide)
  have ho : storeBlock.res.obligs s := by
    simp only [storeBlock.res, Result.obligs, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    change
      accessValid ((((s.getReg .x24 <<< 1) + 2#64) <<< 32 >>> 29) + s.getReg .x9 + 0x1a0#64) 8 = true ∧
      accessValid ((((s.getReg .x24 <<< 1) + 1#64) <<< 32 >>> 29) + s.getReg .x9 + 0x1a0#64) 8 = true ∧
      accessValid (s.getReg .x2 + 48#64) 8 = true ∧
      accessValid (s.getReg .x2 + 40#64) 8 = true ∧ accessValid (s.getReg .x2 + 32#64) 8 = true
    rw [he₂, he₁, hsp]
    exact ⟨slot_valid _ (by omega), slot_valid _ (by omega), by decide, by decide, by decide⟩
  have hs := symRun_sound storeBlock codeAt_verify_block_25cc s hpc ho
  have hnext : t.getReg .x24 = word (c + 1) := by
    change s.getReg .x24 + 1#64 = _
    rw [h24]
    exact bv_ofNat_add _ 1
  have hp : t.pc = if c + 1 = htL l then 0x2614#64 else 0x257c#64 := by
    change (if t.getReg .x24 != s.getReg .x25 then 0x257c#64 else 0x2614#64) = _
    have hl := htL_le_23 l
    have hcEq : word (c + 1) = word (htL l) ↔ c + 1 = htL l := by
      rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    rw [hnext, h25]
    by_cases h : c + 1 = htL l
    · simp [hcEq.mpr h, h]
    · simp [mt hcEq.mp h, h]
  have hm : t.getReg .x18 = (word (nodeCBit120 node) <<< c) ||| mask := by
    change (s.getMem (s.getReg .x2 + 48#64) <<< ((s.getReg .x24).toNat % 64)) ||| s.getReg .x18 = _
    rw [hsp, h24, h18, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega : c < 64)]
    rw [show s.getMem (VerifyAccHtChain.stack + 48#64) = word (nodeCBit120 node) from hnode.2.2]
  have hne : slot (2 * c + 1) ≠ slot (2 * c + 2) := by
    intro h
    have hn := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at hn
    omega
  have hmem (i : Word) : t.getMem i =
      if i = slot (2 * c + 2) then s.getMem (s.getReg .x2 + 40#64)
      else if i = slot (2 * c + 1) then s.getMem (s.getReg .x2 + 32#64) else s.getMem i := by
    simp only [t, Result.toState_getMem, storeBlock.res, memEval, Addr.eval, E.eval, BinOp.eval,
      beq_iff_eq]
    change (if i = ((((s.getReg .x24 <<< 1) + 2#64) <<< 32 >>> 29) + s.getReg .x9 + 0x1a0#64)
      then s.getMem (s.getReg .x2 + 40#64)
      else if i = ((((s.getReg .x24 <<< 1) + 1#64) <<< 32 >>> 29) + s.getReg .x9 + 0x1a0#64)
      then s.getMem (s.getReg .x2 + 32#64) else s.getMem i) = _
    rw [he₂, he₁]
  refine ⟨t, hs, hp, hnext, hm, ?_, ?_, ?_, SymState.regsPreserved (st := storeBlock.res.st) rfl s _, ?_⟩
  · rw [hmem, if_neg hne, if_pos rfl, hsp]
    exact hnode.1
  · rw [hmem, if_pos rfl, hsp]
    exact hnode.2.1
  · intro i hi
    have hf := hi (0x11a0, 0x1320) (by simp)
    have h₀ : i ≠ slot (2 * c + 1) := by
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at hf
      omega
    have h₁ : i ≠ slot (2 * c + 2) := by
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at hf
      omega
    rw [hmem, if_neg h₁, if_neg h₀]
  · intro a h₀ h₁
    rw [hmem, if_neg h₁, if_neg h₀]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsStore

import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame
import ShrincsGolfCandidate.F139_2846.Machine.WireSlots

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBatchPrep

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry (limbsBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame (limbRange)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLoop (LimbsAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLimbs (value push base)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private abbrev word := BitVec.ofNat 64

open private partDigit from ShrincsGolfCandidate.F139_2846.Wire in
def digit (p : Parts) (i : Nat) : Nat :=
  (partDigit p ⟨i % 173, Nat.mod_lt _ (by decide)⟩).val

theorem digit_bound (p : Parts) (i : Nat) : digit p i < 139 := Fin.isLt _

private def digitAddr (i : Nat) : Word :=
  word (if i < 136 then 0x2008 + 24 * i else
    if i < 172 then 0x2ce0 + 16 * (i - 136) else 0x2cc8)

private theorem high_byte (n : NodeM) :
    (extractByte (packNodeM n).2 7).zeroExtend 64 = word n.2.2.val := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, extractByte, BitVec.truncate_eq_setWidth, BitVec.toNat_ushiftRight,
    Nat.reduceMul, Nat.shiftRight_eq_div_pow, packNodeM_snd_toNat, BitVec.toNat_ofNat]
  have h₀ := n.2.1.isLt
  have h₁ := n.2.2.isLt
  omega

open private partDigit from ShrincsGolfCandidate.F139_2846.Wire in
theorem read_digit (s : MachineState) (p : Parts) (hw : WireSlots.At s p)
    (i : Nat) (hi : i < 173) :
    (extractByte (s.getMem (digitAddr i)) 7).zeroExtend 64 = word (digit p i) := by
  have hm := Nat.mod_eq_of_lt hi
  by_cases hc : i < 136
  · let j : Fin 136 := ⟨i, hc⟩
    have ha : digitAddr i = WireSlots.chainAddr j + 8#64 := by
      unfold digitAddr WireSlots.chainAddr
      rw [if_pos hc, bv_ofNat_add, bv_ofNat_add]
      congr 1
      change 0x2008 + 24 * i = (0x2000 + 24 * i) + 8
      omega
    rw [ha, (hw.chains j).2.1]
    exact (high_byte ((p.chains j).1, (p.chains j).2.1.extractLsb' 0 56, (p.chains j).2.2)).trans (by
      simp only [digit, hm, partDigit, hc, ↓reduceDIte, j])
  · by_cases ht : i < 172
    · let j : Fin 36 := ⟨i - 136, by omega⟩
      have ha : digitAddr i = WireSlots.merkleAddr j + 8#64 := by
        unfold digitAddr WireSlots.merkleAddr
        rw [if_neg hc, if_pos ht, bv_ofNat_add, bv_ofNat_add]
        congr 1
        change 0x2ce0 + 16 * (i - 136) = (0x2cd8 + 16 * (i - 136)) + 8
        omega
      rw [ha, (hw.merkles j).2]
      exact (high_byte (p.merkles j)).trans (by simp only [digit, hm, partDigit, hc, ht, ↓reduceDIte, j])
    · have ha : digitAddr i = WireSlots.saltAddr + 8#64 := by simp only [digitAddr, hc, ht, if_false]; rfl
      rw [ha, hw.salt.2.1]
      exact (high_byte (p.salt.1, p.salt.2.1.extractLsb' 0 56, p.salt.2.2)).trans (by
        simp only [digit, hm, partDigit, hc, ht, ↓reduceDIte])

def setup (i : Fin 43) : SymState :=
  { SymState.init with regs := { RegFile.init with
    r2 := .c limbsBase, r8 := .c 373301041#64, r9 := .c 0x2cc8#64,
    r18 := .c 139#64, r19 := .c (word (4 * i.val + 4)),
    r20 := .c (word (4 * i.val + 2)), r21 := .c 24#64, r22 := .c 0x2450#64,
    r23 := .c 137#64, r24 := .c 135#64, r25 := .c 171#64, r26 := .c 0x2460#64 } }

private def callPath (i : Fin 43) : Option Result :=
  pathRun {} signImage sign_pc_tail_push 60 0x2808#64 (setup i)

shrincs_block batch0 := callPath 0
shrincs_block batch1 := callPath 1
shrincs_block batch2 := callPath 2
shrincs_block batch3 := callPath 3
shrincs_block batch4 := callPath 4
shrincs_block batch5 := callPath 5
shrincs_block batch6 := callPath 6
shrincs_block batch7 := callPath 7
shrincs_block batch8 := callPath 8
shrincs_block batch9 := callPath 9
shrincs_block batch10 := callPath 10
shrincs_block batch11 := callPath 11
shrincs_block batch12 := callPath 12
shrincs_block batch13 := callPath 13
shrincs_block batch14 := callPath 14
shrincs_block batch15 := callPath 15
shrincs_block batch16 := callPath 16
shrincs_block batch17 := callPath 17
shrincs_block batch18 := callPath 18
shrincs_block batch19 := callPath 19
shrincs_block batch20 := callPath 20
shrincs_block batch21 := callPath 21
shrincs_block batch22 := callPath 22
shrincs_block batch23 := callPath 23
shrincs_block batch24 := callPath 24
shrincs_block batch25 := callPath 25
shrincs_block batch26 := callPath 26
shrincs_block batch27 := callPath 27
shrincs_block batch28 := callPath 28
shrincs_block batch29 := callPath 29
shrincs_block batch30 := callPath 30
shrincs_block batch31 := callPath 31
shrincs_block batch32 := callPath 32
shrincs_block batch33 := callPath 33
shrincs_block batch34 := callPath 34
shrincs_block batch35 := callPath 35
shrincs_block batch36 := callPath 36
shrincs_block batch37 := callPath 37
shrincs_block batch38 := callPath 38
shrincs_block batch39 := callPath 39
shrincs_block batch40 := callPath 40
shrincs_block batch41 := callPath 41
shrincs_block batch42 := callPath 42

def call (i : Fin 43) : Result :=
  ![batch0.res, batch1.res, batch2.res, batch3.res, batch4.res, batch5.res,
    batch6.res, batch7.res, batch8.res, batch9.res, batch10.res, batch11.res,
    batch12.res, batch13.res, batch14.res, batch15.res, batch16.res, batch17.res,
    batch18.res, batch19.res, batch20.res, batch21.res, batch22.res, batch23.res,
    batch24.res, batch25.res, batch26.res, batch27.res, batch28.res, batch29.res,
    batch30.res, batch31.res, batch32.res, batch33.res, batch34.res, batch35.res,
    batch36.res, batch37.res, batch38.res, batch39.res, batch40.res, batch41.res,
    batch42.res] i

theorem path_cert (i : Fin 43) : callPath i = some (call i) := by
  fin_cases i
  · exact batch0
  · exact batch1
  · exact batch2
  · exact batch3
  · exact batch4
  · exact batch5
  · exact batch6
  · exact batch7
  · exact batch8
  · exact batch9
  · exact batch10
  · exact batch11
  · exact batch12
  · exact batch13
  · exact batch14
  · exact batch15
  · exact batch16
  · exact batch17
  · exact batch18
  · exact batch19
  · exact batch20
  · exact batch21
  · exact batch22
  · exact batch23
  · exact batch24
  · exact batch25
  · exact batch26
  · exact batch27
  · exact batch28
  · exact batch29
  · exact batch30
  · exact batch31
  · exact batch32
  · exact batch33
  · exact batch34
  · exact batch35
  · exact batch36
  · exact batch37
  · exact batch38
  · exact batch39
  · exact batch40
  · exact batch41
  · exact batch42

def loadExpr (i : Nat) : E :=
  .un (.ld .bu 7) (.ld (.c (digitAddr i)))

def addDigit (acc d : E) : E :=
  .bin (.w .add) (.bin .mul acc (.c 139#64)) d

def expected (i : Fin 43) : E :=
  let j := 4 * i.val
  addDigit (addDigit (addDigit (loadExpr (j + 3)) (loadExpr (j + 2))) (loadExpr (j + 1))) (loadExpr j)

theorem call_cert (i : Fin 43) :
    (call i).st.obl = [] ∧ (call i).st.mem = [] ∧
      (call i).pc = .c sign_pc_tail_push ∧ (call i).steps ≤ 60 ∧ (call i).cycles ≤ 90 ∧
      (call i).st.regs.get .x12 = expected i := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBatchPrep

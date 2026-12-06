import ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeMath
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsWords
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorial
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsWords
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop (cumulativeClobbers)

open private resultBits from ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop
open private append_nat from ShrincsGolfCandidate.F139_2846.Machine.SignWotsRankRun

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev oddAddress (n : Nat) : Word := BitVec.ofNat 64 (0x9000 + 16 * n)
abbrev invAddress (n : Nat) : Word := BitVec.ofNat 64 (0xb200 + 16 * n)
abbrev valAddress (n : Nat) : Word := BitVec.ofNat 64 (0xd400 + n)
abbrev chooseAddress (k j : Nat) : Word := BitVec.ofNat 64 (0xfffb80 + 4 * (k * (k + 1) / 2 + j))

def wordAt (s : MachineState) (p : Word) (x : BitVec 128) : Prop :=
  s.getMem (p + 8#64) ++ s.getMem p = x

structure TablesAt (s : MachineState) : Prop where
  odd : ∀ n ≤ 526, wordAt s (oddAddress n) (BitVec.ofNat 128 (oddFactorial n))
  inv : ∀ n ≤ 526, wordAt s (invAddress n) (inverse n)
  val : ∀ n ≤ 526, s.getByte (valAddress n) = BitVec.ofNat 8 (valuation n)
  choose : ∀ k ≤ 22, ∀ j ≤ k, s.getWord32 (chooseAddress k j) = BitVec.ofNat 32 (Nat.choose k j)

abbrev stackRange (p : Word) : List (Nat × Nat) := [(p.toNat, p.toNat + 32)]
abbrev StackValid (p : Word) : Prop := p.toNat % 8 = 0 ∧ p.toNat + 32 ≤ MEMORY_BYTES
abbrev savedReg : Fin 4 → Reg := ![.x19, .x18, .x9, .x8]

def SavedAt (s caller : MachineState) (p : Word) : Prop :=
  ∀ j : Fin 4, s.getMem (p + BitVec.ofNat 64 (8 * j.val)) = caller.getReg (savedReg j)

abbrev acc (s : MachineState) : BitVec 128 := s.getReg .x14 ++ s.getReg .x13

shrincs_block returnBlock := symRun {} sign_block_36c8 0x36c8#64 18

private theorem inv_valid (k d : Nat) (hk : k ≤ 22) (hd : d = 0 ∨ d = 8) :
    accessValid (invAddress k + BitVec.ofNat 64 d) 8 = true := by
  rw [bv_ofNat_add]
  have hNat : (BitVec.ofNat 64 (0xb200 + 16 * k + d)).toNat = 0xb200 + 16 * k + d :=
    bv_ofNat_toNat_of_lt (by rcases hd with rfl | rfl <;> omega)
  apply accessValid_of_nat <;> rw [hNat]
  · unfold MEMORY_BYTES
    rcases hd with rfl | rfl <;> omega
  · rcases hd with rfl | rfl <;> omega

private theorem stack_valid (p : Word) (hp : StackValid p) (j : Fin 4) :
    accessValid (p + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  have ⟨hl, hh⟩ := hp
  have hj := j.isLt
  apply accessValid_of_nat <;> rw [SignWotsSeedLoop.address_toNat p _ (by omega)] <;> omega

/-- Multiply the alternating accumulator by the remaining inverse
    factorial and restore the caller's saved registers. -/
theorem finish (s caller : MachineState) (p : Word) (k : Nat) (sum : BitVec 128)
    (hp : StackValid p) (hk : k ≤ 22) (hpc : s.pc = 0x36c8#64) (hSp : s.getReg .x2 = p)
    (hK : s.getReg .x16 = BitVec.ofNat 64 k) (hSum : acc s = sum)
    (hInv : wordAt s (invAddress k) (inverse k)) (hSave : SavedAt s caller p) :
    ∃ t, Steps signImage s 18 30 t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x2 = p + 32#64 ∧ resultBits t = sum * inverse k ∧
      (∀ j : Fin 4, t.getReg (savedReg j) = caller.getReg (savedReg j)) ∧
      RegsPreserved (.x2 :: .x8 :: .x9 :: .x18 :: .x19 :: cumulativeClobbers) s t ∧ t.mem = s.mem := by
  let t := returnBlock.res.toState s
  have hAddr : ((s.getReg .x16 <<< 4) + 0xb200#64) = invAddress k := by
    rw [hK, BitVec.add_comm]
    have hShift : BitVec.ofNat 64 k <<< 4 = BitVec.ofNat 64 (16 * k) := by
      interval_cases k <;> decide
    rw [hShift, show (0xb200#64 : Word) = BitVec.ofNat 64 0xb200 from rfl, bv_ofNat_add]
  have hAddr8 : ((s.getReg .x16 <<< 4) + 0xb208#64) = invAddress k + 8#64 := by
    rw [← hAddr, BitVec.add_assoc]
    rfl
  have hFour : (4#64 : Word).toNat % 64 = 4 := rfl
  have ho : returnBlock.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [returnBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, Addr.eval, E.eval, BinOp.eval, hFour, hAddr, hAddr8, hSp]
    · exact stack_valid p hp 0
    · exact stack_valid p hp 1
    · exact stack_valid p hp 2
    · exact stack_valid p hp 3
    · exact inv_valid k 8 hk (by decide)
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using inv_valid k 0 hk (by decide)
  refine ⟨t, symRun_sound returnBlock codeAt_sign_block_36c8 s hpc ho, rfl, ?_, ?_, ?_,
    SymState.regsPreserved (st := returnBlock.res.st) rfl s _, rfl⟩
  · change s.getReg .x2 + 32#64 = _
    rw [hSp]
  · let lo := s.getMem (invAddress k)
    let hi := s.getMem (invAddress k + 8#64)
    have hLo : t.getReg .x10 = s.getReg .x13 * lo := by
      simp only [t, Result.toState_getReg, returnBlock.res, RegFile.get, E.eval, BinOp.eval, hFour, hAddr, lo]
      exact BitVec.mul_comm _ _
    have hHi : t.getReg .x11 = rv64_mulhu lo (s.getReg .x13) + lo * s.getReg .x14 + hi * s.getReg .x13 := by
      simp only [t, Result.toState_getReg, returnBlock.res, RegFile.get, E.eval, BinOp.eval, hFour, hAddr, hAddr8, lo, hi]
    have hProd := mul_limbs hi lo (s.getReg .x14) (s.getReg .x13)
    change (t.getReg .x11 ++ t.getReg .x10) = sum * inverse k
    rw [hHi, hLo, BitVec.mul_comm (s.getReg .x13) lo]
    rw [show rv64_mulhu lo (s.getReg .x13) + lo * s.getReg .x14 + hi * s.getReg .x13 =
      rv64_mulhu lo (s.getReg .x13) + hi * s.getReg .x13 + lo * s.getReg .x14 by ac_rfl, hProd]
    have hu : hi ++ lo = inverse k := hInv
    change (hi ++ lo) * acc s = _
    rw [hu, hSum, BitVec.mul_comm]
  · intro j
    have hJ : t.getReg (savedReg j) = s.getMem (p + BitVec.ofNat 64 (8 * j.val)) := by
      fin_cases j
      · change s.getMem (s.getReg .x2) = s.getMem (p + 0#64)
        rw [hSp, BitVec.add_zero]
      · change s.getMem (s.getReg .x2 + 8#64) = s.getMem (p + 8#64)
        rw [hSp]
      · change s.getMem (s.getReg .x2 + 16#64) = s.getMem (p + 16#64)
        rw [hSp]
      · change s.getMem (s.getReg .x2 + 24#64) = s.getMem (p + 24#64)
        rw [hSp]
    exact hJ.trans (hSave j)

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame

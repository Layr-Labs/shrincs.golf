import ShrincsGolfCandidate.V3.CarryMath
import ShrincsGolfCandidate.V3.SignCommon
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.CarryScan

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SignCommon Rv
open ShrincsGolfCandidate.R2a.Digits

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

inductive Side | sign | verify deriving DecidableEq

def Side.image : Side → Image | .sign => Images.signImage | .verify => Images.verifyImage
def Side.start : Side → Word | .sign => 0x1c1c | .verify => 0x19b4
def Side.stop : Side → Word | .sign => 0x2124 | .verify => 0x1d04

private def entry (l : Fin 4) : SymState :=
  { SymState.init with regs := (((RegFile.init.set .x19 (.c (BitVec.ofNat 64 (htW l)))).set
     .x21 (.c (BitVec.ofNat 64 (htLLo l)))).set .x22 (.c (BitVec.ofNat 64 (htLHiC l)))).set .x3 (.c 0x2200) }

shrincs_block sign0 := pathRun {} Side.sign.image Side.sign.stop 200 Side.sign.start (entry 0)
shrincs_block sign1 := pathRun {} Side.sign.image Side.sign.stop 200 Side.sign.start (entry 1)
shrincs_block sign2 := pathRun {} Side.sign.image Side.sign.stop 200 Side.sign.start (entry 2)
shrincs_block sign3 := pathRun {} Side.sign.image Side.sign.stop 200 Side.sign.start (entry 3)
shrincs_block verify0 := pathRun {} Side.verify.image Side.verify.stop 200 Side.verify.start (entry 0)
shrincs_block verify1 := pathRun {} Side.verify.image Side.verify.stop 200 Side.verify.start (entry 1)
shrincs_block verify2 := pathRun {} Side.verify.image Side.verify.stop 200 Side.verify.start (entry 2)
shrincs_block verify3 := pathRun {} Side.verify.image Side.verify.stop 200 Side.verify.start (entry 3)

def result : Side → Fin 4 → Result
  | .sign => ![sign0.res, sign1.res, sign2.res, sign3.res]
  | .verify => ![verify0.res, verify1.res, verify2.res, verify3.res]

private theorem checked (side : Side) (l : Fin 4) :
    pathRun {} side.image side.stop 200 side.start (entry l) = some (result side l) := by
  cases side <;> fin_cases l
  · exact sign0
  · exact sign1
  · exact sign2
  · exact sign3
  · exact verify0
  · exact verify1
  · exact verify2
  · exact verify3
private def divWord (w x : Word) : Nat → Word
  | 0 => x
  | n + 1 => rv64_divu (divWord w x n) w

private theorem divWord_toNat (w x : Word) (hw : w ≠ 0#64) (n : Nat) :
    (divWord w x n).toNat = x.toNat / w.toNat ^ n := by
  induction n with
  | zero => simp [divWord]
  | succ n ih =>
    simp only [divWord, rv64_divu, beq_iff_eq, if_neg hw, BitVec.toNat_udiv, ih,
      Nat.div_div_eq_div_mul, Nat.pow_succ]

private def digitWord (l : Fin 4) (lo hi : Word) (i : Nat) : Word :=
  let w := BitVec.ofNat 64 (htW l)
  if i < htLLo l then rv64_remu (divWord w lo i) w
  else rv64_remu (divWord w hi (i - htLLo l)) w

private abbrev digitAt := carryDigit

private theorem digitWord_eq (l : Fin 4) (lo hi : Word) (i : Nat) :
    digitWord l lo hi i = BitVec.ofNat 64 (digitAt l lo hi i) := by
  have hw : htW l < 2 ^ 64 := by fin_cases l <;> decide
  have hw0 : BitVec.ofNat 64 (htW l) ≠ 0#64 := word_neNat hw (by decide)
    (Nat.ne_of_gt (htW_pos l))
  have hd (x : Word) (n : Nat) :
      rv64_remu (divWord (BitVec.ofNat 64 (htW l)) x n) (BitVec.ofNat 64 (htW l)) =
        BitVec.ofNat 64 (baseWDigit (htW l) x.toNat n) := by
    apply BitVec.eq_of_toNat_eq
    have hm := Nat.mod_lt (x.toNat / htW l ^ n) (htW_pos l)
    unfold baseWDigit
    simp only [rv64_remu, beq_iff_eq, if_neg hw0, BitVec.toNat_umod, divWord_toNat _ _ hw0,
      word_toNat_of_lt _ hw, word_toNat_of_lt _ (hm.trans hw)]
  unfold digitWord digitAt carryDigit
  split <;> exact hd _ _

private def digitWordSum (l : Fin 4) (lo hi : Word) : Nat → Word
  | 0 => 0
  | 1 => digitWord l lo hi 0
  | n + 2 => digitWordSum l lo hi (n + 1) + digitWord l lo hi (n + 1)

private theorem digitWordSum_succ (l : Fin 4) (lo hi : Word) (n : Nat) :
    digitWordSum l lo hi (n + 1) = digitWordSum l lo hi n + digitWord l lo hi n := by
  cases n
  · simp [digitWordSum]
  · rfl

private theorem digitWordSum_eq (l : Fin 4) (lo hi : Word) (n : Nat) :
    digitWordSum l lo hi n = BitVec.ofNat 64 (∑ i ∈ Finset.range n, digitAt l lo hi i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digitWordSum_succ, ih, digitWord_eq, Finset.sum_range_succ, word_addNat]


def keepRegs : List Reg := [.x1,.x3,.x8,.x9,.x14,.x15,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x31]
def lastAddr (l : Fin 4) := 0x2320 + 8*(htL l-1)

structure Prefix (l : Fin 4) (lo hi : Word) (s : MachineState) : Prop where
  low : (s.getReg .x17).toNat = lo.toNat / htLimLo l
  high : (s.getReg .x6).toNat = hi.toNat / htLimHiC l
  sum : s.getReg .x29 = BitVec.ofNat 64 (carryPrefix l lo hi)
  position : s.getReg .x28 = BitVec.ofNat 64 (lastAddr l)
  digits : ∀ i : Fin (htL l-1), MemWord s (0x2320 + 8*i.val)
    (BitVec.ofNat 64 (carryDigit l lo hi i.val))

private theorem finalValues (side : Side) (l : Fin 4) (s : MachineState) :
    Prefix l (s.getReg .x14) (s.getReg .x15) ((result side l).toState s) := by
  have n0 : BitVec.ofNat 64 (htW l) ≠ 0#64 := by fin_cases l <;> decide
  have wr : (BitVec.ofNat 64 (htW l)).toNat = htW l := by fin_cases l <;> decide
  constructor
  · have eq : ((result side l).toState s).getReg .x17 =
        divWord (BitVec.ofNat 64 (htW l)) (s.getReg .x14) (htLLo l) := by cases side <;> fin_cases l <;> rfl
    rw [eq, divWord_toNat _ _ n0, wr]; rfl
  · have eq : ((result side l).toState s).getReg .x6 =
        divWord (BitVec.ofNat 64 (htW l)) (s.getReg .x15) (htLHiC l) := by cases side <;> fin_cases l <;> rfl
    rw [eq, divWord_toNat _ _ n0, wr]; rfl
  · have eq : ((result side l).toState s).getReg .x29 =
        digitWordSum l (s.getReg .x14) (s.getReg .x15) (htL l-1) := by cases side <;> fin_cases l <;> rfl
    rw [eq, digitWordSum_eq]; rfl
  · cases side <;> fin_cases l <;> rfl
  · intro j
    rw [← digitWord_eq]
    cases side <;> fin_cases l <;> fin_cases j <;> rfl

theorem scan (side : Side) (l : Fin 4) (s : MachineState) (pc : s.pc = side.start)
    (radix : s.getReg .x19 = BitVec.ofNat 64 (htW l))
    (low : s.getReg .x21 = BitVec.ofNat 64 (htLLo l))
    (high : s.getReg .x22 = BitVec.ofNat 64 (htLHiC l)) (gp : s.getReg .x3 = 0x2200) :
    let r := result side l
    let t := r.toState s
    Steps side.image s r.steps r.cycles t ∧ r.steps ≤ 195 ∧ r.cycles ≤ 330 ∧
      t.pc = side.stop ∧ Prefix l (s.getReg .x14) (s.getReg .x15) t ∧
      Frame s t (fun a => 0x2320 ≤ a ∧ a < 0x23d0) ∧
      ∀ reg ∈ keepRegs, t.getReg reg = s.getReg reg := by
  dsimp only
  have hentry : (entry l).toState s side.start = s := by
    rw [← pc]
    apply MachineState.ext' <;> try rfl
    funext r
    cases r <;> first | rfl | exact radix.symm | exact low.symm | exact high.symm | exact gp.symm
  have ob : (result side l).obligs s := by cases side <;> fin_cases l <;> trivial
  refine ⟨RvCommon.path_steps (checked side l) ob hentry, ?_, ?_, ?_, finalValues side l s, ?_, ?_⟩
  · cases side <;> fin_cases l <;> decide
  · cases side <;> fin_cases l <;> decide
  · cases side <;> fin_cases l <;> rfl
  · apply Frame.of_constant_writes
    cases side <;> fin_cases l <;> decide +kernel
  · intro r hr
    cases side <;> fin_cases l <;> cases r <;> first | rfl | exact radix.symm | exact low.symm | exact high.symm | exact gp.symm | (simp [keepRegs] at hr)

end ShrincsGolfCandidate.V3.CarryScan

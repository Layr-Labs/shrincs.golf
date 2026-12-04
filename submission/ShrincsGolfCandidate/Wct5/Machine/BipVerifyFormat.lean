import ShrincsGolfCandidate.Wct5.Machine.BipVerifyBlocks
import ShrincsGolfCandidate.Wct5.Machine.BipVerifyFields
import ShrincsGolfCandidate.Wct5.Machine.Helpers

namespace ShrincsGolfCandidate.Wct5.Machine.BipVerifyFormat
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv Helpers BipVerifyBlocks BipVerifyWords
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

def gapWord (packed : Word) : Word := packed - (packed <<< 8) - 0x0101010100#64

theorem gaps_g (s : MachineState) : (gapsState s).getReg .x20 = gapWord (s.getReg .x20) := by
  simp only [gapsState,Result.toState_getReg,gapsSym.res,RegFile.get,E.eval,BinOp.eval,gapWord]
  simp only [BitVec.reduceToNat, Nat.reduceMod, BitVec.sub_eq_add_neg, BitVec.reduceNeg]

theorem gaps_pc (s : MachineState) : (gapsState s).pc =
    if gapWord (s.getReg .x20) &&& 0x8080808080#64 = 0 then 0x1a1c#64 else 0x1b3c#64 := by
  simp only [gapsState,Result.toState_pc,gapsSym.res,E.eval,BinOp.eval,CmpOp.eval,gapWord]
  let v := s.getReg .x20 - (s.getReg .x20 <<< 8)
  change (if (551911719040#64 &&& (v+18446744069397741312#64) != 0#64) = true then 6972#64 else 6684#64) =
    if (v-4311810304#64) &&& 551911719040#64 = 0#64 then 6684#64 else 6972#64
  have hn : v-4311810304#64 = v + 18446744069397741312#64 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [hn,BitVec.and_comm 551911719040#64 (v+18446744069397741312#64)]
  by_cases hz : (v+18446744069397741312#64) &&& 551911719040#64 = 0#64
  · simp only [hz,bne_self_eq_false, Bool.false_eq_true,if_false,if_true]
  · simp [hz]

theorem gaps_mem (s : MachineState) (a : Word) : (gapsState s).getMem a = s.getMem a := rfl

theorem gaps_regs (s : MachineState) : RegsPreserved [.x5,.x20] s (gapsState s) :=
  SymState.regsPreserved (st:=gapsSym.res.st) (by decide) s _

theorem write_sp (s : MachineState) : (writeState s).getReg .x2 = s.getReg .x2 := rfl

theorem write_x5 (s : MachineState) : (writeState s).getReg .x5 = 4096#64 := rfl

theorem write_pc (s : MachineState) : (writeState s).pc = 0x1004#64 := rfl

/-- Every address outside the three restored tail words is left intact. -/
theorem write_mem (s : MachineState) (hb : s.getReg .x27 = 4096#64) (a : Word) :
    let p := s.getReg .x8
    let q := s.getReg .x9
    let r := s.getReg .x18
    let g := s.getReg .x20
    (writeState s).getMem a =
      if a=0xda8#64 then word3 p q r g
      else if a=0xda0#64 then word2 p q r g
      else if a=0xd98#64 then word1 p q r g
      else s.getMem a := by
  simp only [writeState,Result.toState_getMem,writeSym.res,memEval,Addr.eval,E.eval,BinOp.eval,hb,
    word1,word2,word3,field]
  simp only [BitVec.reduceAdd,BitVec.reduceToNat,Nat.reduceMod]
  split_ifs <;> first | rfl | skip
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp

theorem write_before (s : MachineState) (hb : s.getReg .x27 = 4096#64)
    (a : Word) (lo : a.toNat < 3480) : (writeState s).getMem a = s.getMem a := by
  have e1 : a ≠ 0xd98#64 := fun h => by subst a; contradiction
  have e2 : a ≠ 0xda0#64 := fun h => by subst a; contradiction
  have e3 : a ≠ 0xda8#64 := fun h => by subst a; contradiction
  simp only [write_mem s hb a,if_neg e1,if_neg e2,if_neg e3]

theorem write_bytes (st : MachineState) (sig : BipWire.Short) (old : BipWire.Old)
    (he : BipWire.expand sig = some old)
    (hb : st.getReg .x27 = 4096#64)
    (hprefix : ∀ i < 3400, st.getByte (BitVec.ofNat 64 (80+i)) = sig.extractLsb' (8*i) 8)
    (hp : st.getReg .x8 = sig.extractLsb' 27200 64)
    (hq : st.getReg .x9 = sig.extractLsb' 27264 64)
    (hr : (st.getReg .x18).extractLsb' 0 56 = sig.extractLsb' 27328 56)
    (hg : ∀ i : Fin 5, (st.getReg .x20).extractLsb' (8*i.val) 7 =
      BitVec.ofNat 7 (BipGrid.unrank 5 142 (BipWire.short sig).rank.toNat)[4-i.val]!) :
    ∀ i < 3424, (writeState st).getByte (BitVec.ofNat 64 (80+i)) = old.extractLsb' (8*i) 8 := by
  obtain ⟨a,b,c⟩ := BipVerifyFields.words sig old _ _ _ _ he hp hq hr hg
  apply BipVerifyFields.restoredBytes _ sig old (BipVerifyFields.unchangedPrefix sig old he)
  · intro i hi
    rw [← hprefix i hi]
    unfold MachineState.getByte
    rw [write_before st hb]
    have h := alignToDword_add_byteOffset (BitVec.ofNat 64 (80+i))
    have heq : (BitVec.ofNat 64 (80+i)).toNat = 80+i := Nat.mod_eq_of_lt (by omega)
    rw [heq] at h
    omega
  · simpa only [write_mem st hb,BitVec.reduceEq,reduceIte] using a
  · simpa only [write_mem st hb,BitVec.reduceEq,reduceIte] using b
  · simpa only [write_mem st hb,BitVec.reduceEq,reduceIte] using c

end ShrincsGolfCandidate.Wct5.Machine.BipVerifyFormat

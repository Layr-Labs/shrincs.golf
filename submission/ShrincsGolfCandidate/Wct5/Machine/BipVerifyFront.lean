import ShrincsGolfCandidate.Wct5.Machine.BipVerifyBlocks
import ShrincsGolfCandidate.Wct5.Machine.BipVerifyFields
import ShrincsGolfCandidate.Wct5.Machine.Helpers
namespace ShrincsGolfCandidate.Wct5.Machine.BipVerifyFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv Images Helpers BipVerifyBlocks
set_option maxRecDepth 12000

abbrev front (s : MachineState) := frontState (entryState s)
abbrev startup (s : MachineState) := initState (front s)
def rankWord (s : MachineState) : Word := ((s.getMem 0xda8#64) <<< 8) >>> 35

theorem front_run (s : MachineState) (hp : s.pc=0x1000#64) :
    Steps verifyImage s 10 10 (front s) :=
  (entrySteps s hp).trans (frontSteps (entryState s) rfl)

theorem rankWord_eq (s : MachineState) (short : BipWire.Short)
    (hr : (s.getMem 0xda8#64).extractLsb' 0 56 = short.extractLsb' 27328 56) :
    rankWord s = ((BipWire.short short).rank).setWidth 64 := by
  rw [BipWire.short_rank]
  have part := congrArg (fun u : BitVec 56 => u.extractLsb' 27 29) hr
  have hp {w : Nat} (v : BitVec w) (o : Nat) :
      (v.extractLsb' o 56).extractLsb' 27 29 = v.extractLsb' (o+27) 29 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi,show 27+i<56 by omega,Nat.add_assoc]
  simp only [hp,Nat.reduceAdd,Nat.zero_add] at part
  rw [← part]
  unfold rankWord
  generalize s.getMem 0xda8#64 = v
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp

theorem front_pc (s : MachineState) (short : BipWire.Short)
    (hr : rankWord s = (BipWire.short short).rank.setWidth 64) :
    (front s).pc = if (BipWire.short short).rank.toNat < 534017484 then 0x19b4#64 else 0x1b3c#64 := by
  change (if !(BitVec.ult (rankWord s) 534017484#64) then 0x1b3c#64 else 0x19b4#64) = _
  rw [hr]
  have hh : (BipWire.short short).rank.toNat < 18446744073709551616 := lt_trans (BipWire.short short).rank.isLt (by decide)
  by_cases ok : (BipWire.short short).rank.toNat < 534017484 <;>
    simp [BitVec.ult_eq_decide,BitVec.toNat_setWidth,Nat.mod_eq_of_lt hh,ok]

structure Loaded (s t : MachineState) : Prop where
  sp : t.getReg .x2 = s.getReg .x2
  mem : ∀ a, t.getMem a = s.getMem a
  p : t.getReg .x8 = s.getMem 0xd98#64
  q : t.getReg .x9 = s.getMem 0xda0#64
  r : t.getReg .x18 = s.getMem 0xda8#64
  base : t.getReg .x27 = 4096#64

theorem startup_spec (s : MachineState) (short : BipWire.Short)
    (hr : rankWord s = (BipWire.short short).rank.setWidth 64) :
    Loaded s (startup s) ∧ (startup s).pc=0x19c0#64 ∧
    (startup s).getReg .x21=146#64 ∧ (startup s).getReg .x22=5#64 ∧ (startup s).getReg .x20=0#64 ∧
    (startup s).getReg .x23=BitVec.ofNat 64 (BipWire.short short).rank.toNat := by
  refine ⟨⟨rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,?_⟩
  change rankWord s=_
  rw [hr]
  exact BitVec.eq_of_toNat_eq (by simp)

theorem reject_result (s : MachineState) :
    fetch verifyImage (rejectState s) = some (.base .ECALL) ∧
    (rejectState s).getReg .x5 = 1#64 ∧ (rejectState s).getReg .x10 = 1#64 := by
  have hp : (rejectState s).pc = 0x1b44#64 := rfl
  have h : CodeAt verifyImage 0x1b44#64 [0x00000073#32] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  exact ⟨(CodeAt.fetch h _ hp).trans rfl,rfl,rfl⟩

end ShrincsGolfCandidate.Wct5.Machine.BipVerifyFront

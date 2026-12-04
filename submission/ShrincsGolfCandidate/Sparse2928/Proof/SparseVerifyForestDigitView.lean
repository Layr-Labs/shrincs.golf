import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRowLoad
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestOuter
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

def merge (a b : BitVec 32) : Word := (b.zeroExtend 64 <<< 32) ||| (a.zeroExtend 64)

theorem unpack (a b : BitVec 32) : extractWord32 (merge a b) 0=a ∧ extractWord32 (merge a b) 1=b := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  all_goals simp (disch:=omega) [merge,extractWord32,BitVec.truncate,BitVec.zeroExtend,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_of_ge,Nat.add_comm i 32]

theorem stored (old : Word) (a : BitVec 32) : extractWord32 (replaceWord32 old 0 ((a.signExtend 64).truncate 32)) 0=a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch:=omega) [extractWord32,replaceWord32,BitVec.truncate,BitVec.zeroExtend,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_signExtend,BitVec.getLsbD_of_ge]
  have same : (a.signExtend 64).getLsbD i=a.getLsbD i := by
    rw [BitVec.getLsbD_signExtend];simp [hi,show i<64 by omega]
  simpa only [BitVec.getLsbD_eq_getElem (show i<64 by omega),BitVec.getLsbD_eq_getElem hi] using same

def localDigit (j : Nat) := BitVec.ofNat 64 (0xffe810+4*j)
theorem packed0 (s : MachineState) (l : Fin 11) :
    ((prog l).toState s).getMem 0xffe810=merge (s.getWord32 (wordAddr l.val 0)) (s.getWord32 (wordAddr l.val 1)) := by fin_cases l <;> rfl
theorem packed2 (s : MachineState) (l : Fin 11) :
    ((prog l).toState s).getMem 0xffe818=merge (s.getWord32 (wordAddr l.val 2)) (s.getWord32 (wordAddr l.val 3)) := by fin_cases l <;> rfl
theorem packed4 (s : MachineState) (l : Fin 11) :
    ((prog l).toState s).getMem 0xffe820=replaceWord32 (s.getMem 0xffe820) 0 (((s.getWord32 (wordAddr l.val 4)).signExtend 64).truncate 32) := by fin_cases l <;> rfl

theorem copied (s : MachineState) (l : Fin 11) (j : Fin 5) :
    ((prog l).toState s).getWord32 (localDigit j.val)=s.getWord32 (wordAddr l.val j.val) := by
  fin_cases j
  · change extractWord32 (((prog l).toState s).getMem 0xffe810) 0=_
    rw [packed0];exact (unpack ..).1
  · change extractWord32 (((prog l).toState s).getMem 0xffe810) 1=_
    rw [packed0];exact (unpack ..).2
  · change extractWord32 (((prog l).toState s).getMem 0xffe818) 0=_
    rw [packed2];exact (unpack ..).1
  · change extractWord32 (((prog l).toState s).getMem 0xffe818) 1=_
    rw [packed2];exact (unpack ..).2
  · change extractWord32 (((prog l).toState s).getMem 0xffe820) 0=_
    rw [packed4];exact stored .. 

theorem values (s : MachineState) (l : Fin 11) : Loaded s ((prog l).toState s) l := by
  have dj : depth l.val<5 := by revert l;decide +kernel
  have c:=copied s l ⟨depth l.val,dj⟩
  have d : ((prog l).toState s).getReg .x14 = (((prog l).toState s).getWord32 (localDigit (depth l.val))).signExtend 64 := by fin_cases l <;> rfl
  have v:=d.trans (congrArg (fun x:BitVec 32=>x.signExtend 64) c)
  fin_cases l <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,v,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.Sparse2928.VerifyForestRows
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestRows.values

import ShrincsGolfCandidate.Bgs4.Machine.WidthInitMemory
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private theorem copied_byte (old src : Word) (j : Nat) (hj : j<5) :
    extractByte (copied old src) j=extractByte src j := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  unfold extractByte
  simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.truncate_eq_setWidth,copied,
    BitVec.getLsbD_or,BitVec.getLsbD_and]
  interval_cases j <;> interval_cases i <;> simp

private theorem clear_byte (x : Word) (j : Nat) (hj : j<7) :
    extractByte ((x >>> 56) <<< 56) j=0 := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  unfold extractByte
  simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.truncate_eq_setWidth]
  interval_cases j <;> interval_cases i <;> simp

theorem prepared_saved (s : MachineState) (j : Nat) (hj : j<29) :
    (prepared s).getByte (BitVec.ofNat 64 (0x20000+j))=s.getByte (BitVec.ofNat 64 (3040+j)) := by
  unfold MachineState.getByte
  interval_cases j <;> first | rfl | (change extractByte ((prepared s).getMem 131096) _ = _;rw [saved_last];apply copied_byte;decide)

theorem prepared_clear (s : MachineState) (j : Nat) (hj : j<23) :
    (prepared s).getByte (BitVec.ofNat 64 (3040+j))=0 := by
  unfold MachineState.getByte
  by_cases small : j<16
  · have zero : ∀ (k : Nat), extractByte (0#64) k=0 := by intro k; simp [extractByte]
    interval_cases j <;> apply zero
  · have al : alignToDword (BitVec.ofNat 64 (3040+j))=3056#64 := by interval_cases j <;> decide
    have bo : byteOffset (BitVec.ofNat 64 (3040+j))=j-16 := by interval_cases j <;> decide
    rw [al,bo,show (prepared s).getMem 3056#64=((s.getMem 3056#64) >>> 56) <<< 56 from rfl]
    exact clear_byte _ _ (by omega)

theorem prepared_cursor (s : MachineState) :
    ((prepared s).getMem 131104).extractLsb' 0 32=0 := by
  change (StoreKind.w.merge (s.getMem 131104) 0 0).extractLsb' 0 32=0
  simp only [StoreKind.merge,replaceWord32]
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_or,BitVec.getLsbD_and]
  interval_cases i <;> simp

theorem output_saved (s : MachineState) (j : Nat) (hj : j<29) :
    (output s).getByte (BitVec.ofNat 64 (0x20000+j))=s.getByte (BitVec.ofNat 64 (3040+j)) := by
  apply Eq.trans _ (prepared_saved s j hj)
  unfold MachineState.getByte
  rw [output,write_frame (pass2 s) _ (by interval_cases j <;> decide)]
  rfl

theorem output_clear (s : MachineState) (j : Nat) (hj : j<23) :
    (output s).getByte (BitVec.ofNat 64 (3040+j))=0 := by
  apply Eq.trans _ (prepared_clear s j hj)
  unfold MachineState.getByte
  rw [output,write_frame (pass2 s) _ (by interval_cases j <;> decide)]
  rfl

theorem output_cursor (s : MachineState) :
    ((output s).getMem 131104).extractLsb' 0 32=0 := by
  rw [output,write_frame (pass2 s) _ (by decide)]
  exact prepared_cursor s

theorem preserved_registers (s : MachineState) (r : Reg)
    (keep : r ∈ [.x1,.x2,.x3,.x4,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]) :
    (retState (output s)).getReg r=s.getReg r ∧ (retState (invalid s)).getReg r=s.getReg r := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at keep
  rcases keep with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> exact ⟨rfl,rfl⟩

end ShrincsGolfCandidate.Bgs4.Machine.WidthInit

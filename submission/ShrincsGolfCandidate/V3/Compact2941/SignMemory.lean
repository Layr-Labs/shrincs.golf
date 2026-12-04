import ShrincsGolfCandidate.V3.SignCommon
import ShrincsGolfCandidate.V3.Compact2941.SignMachine
import ShrincsGolfCandidate.V3.Compact2941.Wire
namespace ShrincsGolfCandidate.V3.Compact2941.SignMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv ShrincsGolfCandidate.V3.SignCommon
set_option maxRecDepth 20000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 30000

theorem read29 (t : MachineState) : readBuffer t 3040 29 =
    (t.getMem 3064).extractLsb' 0 40 ++ (t.getMem 3056 ++ (t.getMem 3048 ++ t.getMem 3040)) := by
  have seven : readBuffer t 3064 5 = (t.getMem 3064).extractLsb' 0 40 := by
    have h := readBuffer_extract t 3064 8 0 5 (by decide)
    rw [readBuffer_word t 3064 (by decide) (by decide)] at h
    exact h.symm
  rw [readBuffer_append t 3040 24 5,readBuffer_append t 3040 16 8,readBuffer_append t 3040 8 8]
  simp only [Nat.reduceAdd,BitVec.cast_eq,seven]
  rw [readBuffer_word t 3040 (by decide) (by decide),readBuffer_word t 3048 (by decide) (by decide),
     readBuffer_word t 3056 (by decide) (by decide)]
  rfl

theorem prefix_eq (s : MachineState) :
    readBuffer (accept.res.toState s) 128 2912 = readBuffer s 128 2912 := by
  have frame : Frame s (accept.res.toState s) (fun a => 3040≤a ∧ a<3072) :=
    Frame.of_constant_writes s accept.res _ (by decide +kernel)
  apply buffer_ext
  intro i hi
  rw [readBuffer_byte _ _ _ _ hi,readBuffer_byte _ _ _ _ hi]
  have pos : 128+i=(128+8*(i/8))+i%8 := by omega
  rw [pos,getByte_at_word _ _ _ (by omega) (Nat.mod_lt _ (by decide)) (by omega),
    getByte_at_word _ _ _ (by omega) (Nat.mod_lt _ (by decide)) (by omega),
    frame _ (by omega) (by omega)]

/-- All ordinary 128-bit signature nodes preserve their original wire representation. -/
theorem raw_prefix (s : MachineState) (sig : Spec.Sig)
    (hn : ∀ i : Fin 182, MemNode s (128+16*i.val) (Spec.sigNode sig i)) :
    readBuffer s 128 2912 = (Wire.longView (Spec.encodeSig sig)).lowNodes := by
  apply buffer_ext
  intro i hi
  let j : Fin 368 := ⟨i/8,by omega⟩
  let n : Fin 182 := ⟨j.val/2,by dsimp [j];omega⟩
  have hj : j.val<364 := by dsimp [j];omega
  have wk := Requests.unpackWord_packWords (Spec.sigWord sig) j
  change (Spec.encodeSig sig).extractLsb' (64*j.val) 64=Spec.sigWord sig j at wk
  have byte := congrArg (fun w : Word => w.extractLsb' (8*(i%8)) 8) wk
  rw [extract_nested _ _ _ _ _ (by omega)] at byte
  have sumOfs : 64*j.val+8*(i%8)=8*i := by dsimp [j];omega
  rw [sumOfs] at byte
  change _= ((Spec.encodeSig sig).extractLsb' 0 23296).extractLsb' (8*i) 8
  rw [extract_nested _ _ _ _ _ (by omega),Nat.zero_add,byte,readBuffer_byte s 128 2912 i hi]
  have pos : 128+i=(128+8*j.val)+i%8 := by dsimp [j];omega
  rw [pos,getByte_at_word _ _ _ (by omega) (Nat.mod_lt _ (by decide)) (by omega)]
  congr 1
  unfold Spec.sigWord
  rw [dif_pos hj]
  by_cases odd : j.val%2=1
  · rw [if_pos odd,show 128+8*j.val=128+16*n.val+8 by dsimp [n];omega]
    exact (hn n).2
  · rw [if_neg odd,show 128+8*j.val=128+16*n.val by dsimp [n];omega]
    exact (hn n).1
end ShrincsGolfCandidate.V3.Compact2941.SignMachine

import ShrincsGolfCandidate.Trim2810.TailLayout
namespace ShrincsGolfCandidate.Trim2810.TailData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def SameAt (base sentinel : Word) (u v : List Byte) : Prop :=
  ∀ s : MachineState, s.getMem sentinel = 0 → s.writeBytesAsWords base u = s.writeBytesAsWords base v

theorem wordStep (base sentinel : Word) {u v : List Byte} (a b c d e f g h : Byte)
    (ne : sentinel ≠ base) (next : SameAt (base+8) sentinel u v) :
    SameAt base sentinel (a::b::c::d::e::f::g::h::u) (a::b::c::d::e::f::g::h::v) := by
  intro s zero
  rw [MachineState.writeBytesAsWords, MachineState.writeBytesAsWords]
  apply next
  simpa only [MachineState.getMem_setMem_ne ne] using zero

theorem unchanged (s : MachineState) (a : Word) (h : s.getMem a = 0) : s.setMem a 0 = s := by
  have f : (fun x => if x == a then 0 else s.mem x) = s.mem := by
    funext x
    by_cases eq : x = a
    · subst x; simpa only [beq_self_eq_true, if_true, MachineState.getMem] using h.symm
    · simp [eq]
  unfold MachineState.setMem
  rw [f]

theorem finalWord (base : Word) (v : Byte) (ne : base + 8 ≠ base) :
    SameAt base (base+8) [v] [v,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by
  intro s zero
  simp only [MachineState.writeBytesAsWords, List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero, List.drop_nil, List.take_nil]
  change s.setMem base (bytesToWordLE [v]) = (s.setMem base (bytesToWordLE [v])).setMem (base+8) 0
  exact (unchanged _ _ ((MachineState.getMem_setMem_ne ne).trans zero)).symm

end ShrincsGolfCandidate.Trim2810.TailData

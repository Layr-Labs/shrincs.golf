import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeGather
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeRows
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeBlocks VerifyDecodeRouteBlocks VerifyDecodeDivWord
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
def saved (i : Fin 9) : Reg := [Reg.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24].getD i.val .x0
def address (i : Fin 9) := W (0xffea68-8*i.val)
abbrev stable (r : Reg) := r∈[Reg.x1,.x3,.x4,.x25,.x26,.x27]
def outside (a : Word) := (a.toNat<0xffea08 ∨ 0xffea70≤a.toNat) ∧ (a.toNat<0xffeb08 ∨ 0xffec48≤a.toNat)

structure Frame (s t : MachineState) : Prop where
  sp : t.getReg .x2=0xffea00
  saves : ∀ i : Fin 9,t.getMem (address i)=s.getReg (saved i)
  regs : ∀ r, stable r → t.getReg r=s.getReg r
  mem : ∀ a, outside a → t.getMem a=s.getMem a

private theorem save_pos : ∀ i : Fin 9, (address i).toNat<0xffeb08 := by decide +kernel

theorem load (s : MachineState) : Frame s (loadDigest.res.toState s) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i;fin_cases i <;> rfl
  · intro r h;cases r <;> first | rfl | exact False.elim (absurd h (by decide))
  · intro a h
    exact result_frame_outside_constants loadDigest.res s 0xffea08 0xffea70 a h.1 (by decide +kernel)

theorem guard {s u v : MachineState} (f : Frame s u) (g : VerifyDecodeCut.Frame u v) : Frame s v := by
  exact ⟨(g.1 .x2 (by decide)).trans f.sp,fun i => (congrFun g.2 _).trans (f.saves i),
    fun r hr => (g.1 r (by cases r <;> first | decide | exact False.elim (absurd hr (by decide)))).trans (f.regs r hr),
    fun a ha => (congrFun g.2 _).trans (f.mem a ha)⟩

theorem route_frame {s u : MachineState} (f : Frame s u) :
    Frame s (initRank.res.toState (route.res.toState u)) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i
    exact (result_frame_outside_constants route.res u 0xffeb08 0xffeb70 _ (Or.inl (save_pos i)) (by decide +kernel)).trans (f.saves i)
  · intro r h
    apply Eq.trans _ (f.regs r h)
    cases r <;> first | rfl | exact False.elim (absurd h (by decide))
  · intro a ha
    exact (result_frame_outside_constants route.res u 0xffeb08 0xffec48 a ha.2 (by decide +kernel)).trans (f.mem a ha)

theorem tables {s t : MachineState} (f : Frame s t) (tab : VerifyDecodeData.Present s) :
    VerifyDecodeData.Present t := by
  intro a ha
  exact (f.mem a ⟨Or.inr (by omega),Or.inr (by omega)⟩).trans (tab a ha)

theorem fixed (u : MachineState) : VerifyDecodeRowHead.Fixed (initRank.res.toState (route.res.toState u)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.Sparse2928.VerifyDecodeFrame

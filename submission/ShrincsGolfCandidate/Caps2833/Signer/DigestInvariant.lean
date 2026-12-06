import ShrincsGolfCandidate.Caps2833.Signer.Projected
import ShrincsGolfCandidate.Caps2833.Signer.DigestInput

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.Digest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Fixed (s : MachineState) (p : Logical.Position) (l : Fin 4) (bl bh : Word) : Prop where
  stackAt : s.getReg .x2=stack
  divisor : s.getReg .x24=36079#64
  mul : s.getReg .x25=22193#64
  lo : s.getReg .x17= ~~~bl
  hi : s.getReg .x16= ~~~bh
  words : RankArithmetic.value (s.getReg .x15) (s.getReg .x14)=(params (route p) l).words
  stride : s.getReg .x30=0x1000000#64

structure LoopHead (s : MachineState) (p : Logical.Position) (l : Fin 4) (child : Dig) (bl bh : Word)
    (counter fuel : Nat) extends Fixed s p l bl bh where
  pc : s.pc = if fuel=0 then 0x1cc8#64 else 0x1c18#64
  ctr : s.getReg .x27=BitVec.ofNat 64 counter
  left : s.getReg .x7=BitVec.ofNat 64 fuel
  input : args s l (leafId p l) (treeId p l) counter child

def stepTemps : List Reg := [.x5,.x7,.x10,.x11,.x12,.x27,.x28]

theorem fixed_transfer {s t : MachineState} {p : Logical.Position} {l : Fin 4} {bl bh : Word}
    (keep : RegsPreserved stepTemps s t) (pr : Fixed s p l bl bh) : Fixed t p l bl bh := by
  refine ⟨(keep .x2 (by decide)).trans pr.stackAt,(keep .x24 (by decide)).trans pr.divisor,
    (keep .x25 (by decide)).trans pr.mul,(keep .x17 (by decide)).trans pr.lo,
    (keep .x16 (by decide)).trans pr.hi,?_,(keep .x30 (by decide)).trans pr.stride⟩
  rw [keep .x15 (by decide),keep .x14 (by decide),pr.words]

private theorem after_keep (s : MachineState) (a : Dig) : RegsPreserved stepTemps s (next (done s a)) :=
  (done_regs _ _).trans (next_keep _) (by intro r h;simp [temp] at h;simp [stepTemps];tauto)
    (by intro r h;simp at h;simp [stepTemps];tauto)

theorem head_next {s : MachineState} {p : Logical.Position} {l : Fin 4} {child : Dig} {bl bh : Word}
    {c n : Nat} (pr : LoopHead s p l child bl bh c (n+1)) (a : Dig) (small : c+n+1<2^31) :
    LoopHead (next (done s a)) p l child bl bh (c+1) n := by
  have keep:=done_regs s a
  obtain ⟨ctr,left,pc⟩:=next_count (done s a) c n ((keep .x27 (by decide)).trans pr.ctr)
    ((keep .x7 (by decide)).trans pr.left) (by omega) (by omega)
  exact ⟨fixed_transfer (after_keep s a) pr.toFixed,pc,ctr,left,
    next_args _ _ _ _ _ child (done_args _ _ pr.stackAt _ _ _ _ _ pr.input)
      ((keep .x30 (by decide)).trans pr.stride)⟩

#print axioms head_next
end ShrincsGolfCandidate.Caps2833.Signer.Digest

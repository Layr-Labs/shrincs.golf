import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafHash
namespace ShrincsGolfCandidate.Sparse2928.SignLeafGather
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
abbrev W := BitVec.ofNat 64
abbrev sp : Word := 0xffa9c0
abbrev src : Nat := 0xffdcb8
def entry (n : Nat) := pin (pin (pin (pin SymState.init .x2 sp) .x8 (W n)) .x13 0) .x14 0
shrincs_block one := pathRun {} Images.signImage 0x1c48 40 0x1c0c (entry 1)
shrincs_block two := pathRun {} Images.signImage 0x1c48 40 0x1c0c (entry 2)
def clear (n : Nat) := pin (pin SymState.init .x10 (W (src+16+16*n))) .x27 (W (src+64))
shrincs_block c1 := pathRun {} Images.signImage 0x1c58 15 0x1c4c (clear 1)
shrincs_block c2 := pathRun {} Images.signImage 0x1c58 15 0x1c4c (clear 2)
shrincs_block getClear := symRunAux {} (Images.signCode.drop 786) 0x1c48 1 (pin SymState.init .x2 sp)
def state (s : MachineState) : Bool → MachineState
  | false => one.res.toState s
  | true => two.res.toState s
def cleared (s : MachineState) : Bool → MachineState
  | false => c1.res.toState (getClear.res.toState s)
  | true => c2.res.toState (getClear.res.toState s)
abbrev count (two : Bool) : Nat := if two then 2 else 1
structure Input (s : MachineState) (two : Bool) : Prop where
  stack : s.getReg .x2=sp
  length : s.getReg .x8=W (count two)
  stop : s.getReg .x27=W (src+64)
  cursor : s.getMem 0xffaa58=W (src+16+16*count two)
  zero0 : s.getReg .x13=0
  zero1 : s.getReg .x14=0
def held (r : Reg) := !([Reg.x10,.x11,.x12,.x13,.x14,.x15,.x16].contains r)
structure Out (s t : MachineState) (b : Bool) : Prop where
  pc : t.pc=0x1c58
  mask : t.getReg .x13=if b then (s.getMem 0xffaaf8 ||| (s.getMem 0xffab10 <<< (1:Nat))) else s.getMem 0xffaaf8
  lo0 : t.getMem 0xffdcc8=s.getMem 0xffaae8
  hi0 : t.getMem 0xffdcd0=s.getMem 0xffaaf0
  lo1 : t.getMem 0xffdcd8=if b then s.getMem 0xffab00 else 0
  hi1 : t.getMem 0xffdce0=if b then s.getMem 0xffab08 else 0
  zero6 : t.getMem 0xffdce8=0
  zero7 : t.getMem 0xffdcf0=0
  regs (r : Reg) : held r=true → t.getReg r=s.getReg r
  mem (a : Word) : (a.toNat < src+16 ∨ src+64 ≤ a.toNat) → t.getMem a=s.getMem a

theorem run (s : MachineState) (b : Bool) (pc : s.pc=0x1c0c) (h : Input s b) :
    ∃ t k, Steps Images.signImage s k k t ∧ k≤44 ∧ Out s t b := by
  cases b
  case false =>
    let a := one.res.toState s
    have x := path_steps one (s:=s) trivial (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s pc) h.stack) h.length) h.zero0) h.zero1)
    have y := block_steps getClear (codeAt_drop Images.signImage 0x1c48 786 rfl (by decide)) (s:=a) trivial (pin_entry (init_entry a rfl) rfl)
    have z := path_steps c1 (s:=getClear.res.toState a) trivial (pin_entry (pin_entry (init_entry _ rfl) h.cursor) h.stop)
    refine ⟨_,_,(x.trans y).trans z,by decide, rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
    · change (s.getMem 0xffaaf8 <<< (0:Nat)) ||| 0 = s.getMem 0xffaaf8
      simp
    · intro r hr;cases r <;> first | cases (show false=true from hr) | exact h.stack.symm | exact h.length.symm | exact h.stop.symm | rfl
    · intro ad had
      refine (result_frame_outside_constants c1.res _ (src+16) (src+64) _ had (by decide +kernel)).trans ?_
      exact result_frame_outside_constants one.res _ (src+16) (src+64) _ had (by decide +kernel)
  case true =>
    let a := two.res.toState s
    have x := path_steps two (s:=s) trivial (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s pc) h.stack) h.length) h.zero0) h.zero1)
    have y := block_steps getClear (codeAt_drop Images.signImage 0x1c48 786 rfl (by decide)) (s:=a) trivial (pin_entry (init_entry a rfl) rfl)
    have z := path_steps c2 (s:=getClear.res.toState a) trivial (pin_entry (pin_entry (init_entry _ rfl) h.cursor) h.stop)
    refine ⟨_,_,(x.trans y).trans z,by decide, rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
    · change (s.getMem 0xffab10 <<< (1:Nat)) ||| ((s.getMem 0xffaaf8 <<< (0:Nat)) ||| 0) = s.getMem 0xffaaf8 ||| (s.getMem 0xffab10 <<< (1:Nat))
      simp [BitVec.or_comm]
    · intro r hr;cases r <;> first | cases (show false=true from hr) | exact h.stack.symm | exact h.length.symm | exact h.stop.symm | rfl
    · intro ad had
      refine (result_frame_outside_constants c2.res _ (src+16) (src+64) _ had (by decide +kernel)).trans ?_
      exact result_frame_outside_constants two.res _ (src+16) (src+64) _ had (by decide +kernel)
end ShrincsGolfCandidate.Sparse2928.SignLeafGather
#print axioms ShrincsGolfCandidate.Sparse2928.SignLeafGather.run

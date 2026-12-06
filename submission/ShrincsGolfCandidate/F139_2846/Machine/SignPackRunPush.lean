import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunPush

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry (limbsBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame (limbRange)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLoop (LimbsAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLimbs (value push base push_reconstruct)

abbrev clobbers : List Reg := [.x11, .x10, .x12, .x13, .x14]

/-- The arithmetic state of the 44 limbs used by the packer. -/
structure AccAt (s : MachineState) (acc : Nat) : Prop where
  exists_limbs : ∃ xs : List (BitVec 32), xs.length = 44 ∧ LimbsAt s 0xfff4d0 xs ∧ value xs = acc

theorem run (s : MachineState) (acc radix digit : Nat) (ret : Word)
    (hp : s.pc = sign_pc_tail_push) (ha : AccAt s acc)
    (hptr : s.getReg .x10 = limbsBase) (hr : s.getReg .x11 = BitVec.ofNat 64 radix)
    (hd : s.getReg .x12 = BitVec.ofNat 64 digit) (hra : s.getReg .x1 = ret)
    (hal : ret &&& (~~~1#64) = ret)
    (hs : radix < base) (hD : digit < radix) (hfit : acc * radix + digit < base ^ 44) :
    ∃ t, Steps signImage s 359 491 t ∧ t.pc = ret ∧ AccAt t (acc * radix + digit) ∧
      RegsPreserved clobbers s t ∧ MemEqOutside limbRange s t := by
  obtain ⟨xs, hl, hv, he⟩ := ha.exists_limbs
  have hf : value xs * radix + digit < base ^ 44 := by rwa [he]
  obtain ⟨t, hsteps, hret, _, hlimbs, hvalue, hregs, hmem⟩ :=
    SignTailLoop.run s xs 0xfff4d0 radix digit hp hptr hl (by decide)
      (by decide) hs hD hf hr hd hv
  rw [hra, hal] at hret
  refine ⟨t, hsteps, hret, ⟨_, ?_, hlimbs, hvalue.trans ?_⟩, hregs,
    SignPackRunFrame.limbWordFrame hsteps hmem⟩
  · exact (push_reconstruct radix digit xs hD).2.1.trans hl
  · rw [he]

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunPush

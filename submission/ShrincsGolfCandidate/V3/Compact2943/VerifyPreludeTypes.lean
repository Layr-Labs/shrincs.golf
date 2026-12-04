import ShrincsGolfCandidate.V3.Compact2943.VerifyRaw

namespace ShrincsGolfCandidate.V3.Compact2943.VerifyPrelude
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon VerifyMixed
open VerifyBars (W)

structure Ready (s t : MachineState) (p : Counters.Packed) : Prop where
  pc : t.pc=0x20fc
  counters : VerifyRaw.RawRegs t (Counters.decode p)
  words : Words t (s.getMem 0xbe0) (s.getMem 0xbe8) (s.getMem 0xbf0) (s.getMem 0xbf8)
  mem : ∀ a,t.getMem a=s.getMem a
  regs : Saves s t

def Contract : Prop := ∀ (s : MachineState) (p : Counters.Packed),
  s.pc=0x1000 → field (s.getMem 0xbf8)=W p.mixed.toNat →
  VerifyRaw.LowBits (s.getMem 0xbf0) (s.getMem 0xbf8) p →
  ∃ k c t,k≤520 ∧ c≤920 ∧ Steps VerifyImage.image s k c t ∧
    if Counters.valid p ∧ Wire.inRange (Counters.decode p) then Ready s t p
    else fetch VerifyImage.image t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧ t.getReg .x10=1

end ShrincsGolfCandidate.V3.Compact2943.VerifyPrelude

import ShrincsGolfCandidate.V3.Compact2943.SignArithmetic
import ShrincsGolfCandidate.V3.Compact2943.SignMachine
import ShrincsGolfCandidate.V3.Compact2943.Wire
namespace ShrincsGolfCandidate.V3.Compact2943.SignMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 600000
structure Fields (s : MachineState) (p : Wire.Parts) : Prop where
  w0 : s.getMem 0x2410=(p.w02.extractLsb' 0 21).setWidth 64
  w2 : s.getMem 0x2420=(p.w02.extractLsb' 21 20).setWidth 64
  w1 : s.getMem 0x2418=(p.w13.extractLsb' 0 22).setWidth 64
  w3 : s.getMem 0x2428=(p.w13.extractLsb' 22 22).setWidth 64
  fts : s.getMem 0x2408=p.bgs.setWidth 64
  f : s.getMem 0x2400=p.f.setWidth 64
  c0 : (s.getMem 0x23e0).toNat=p.c0.toNat
  c1 : (s.getMem 0x23e8).toNat=p.c1.toNat
  c2 : (s.getMem 0x23f0).toNat=p.c2.toNat
  c3 : (s.getMem 0x23f8).toNat=p.c3.toNat

theorem Fields.raw {s : MachineState} {p : Wire.Parts} (h : Fields s p) :
    raw (s.getMem 0x23e0) (s.getMem 0x23e8) (s.getMem 0x23f0) (s.getMem 0x23f8)=p.raw := by
  simp only [SignMachine.raw,Wire.Parts.raw,h.c0,h.c1,h.c2,h.c3]

theorem Fields.guard {s : MachineState} {p : Wire.Parts} (h : Fields s p) :
    BitVec.ult 15 (guardValue s) = decide (¬Counters.packable p.raw) := by
  rw [guardValue,guard_ok,h.raw]

theorem Fields.rank {s : MachineState} {p : Wire.Parts} (h : Fields s p) (ok : Counters.packable p.raw) :
    rankValue s = BitVec.ofNat 64 (Counters.word p.raw) := by
  rw [rankValue,mixed_eq _ _ _ _ (h.raw ▸ ok),h.raw]
end ShrincsGolfCandidate.V3.Compact2943.SignMachine

import ShrincsGolfCandidate.V3.Compact2941.SignArithmetic
import ShrincsGolfCandidate.V3.Compact2941.SignMachine
import ShrincsGolfCandidate.V3.Compact2941.Wire
namespace ShrincsGolfCandidate.V3.Compact2941.SignMachine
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
    raw ((s.getMem 0x23e0) >>> 4) ((s.getMem 0x23e8) >>> 4) ((s.getMem 0x23f0) >>> 4) ((s.getMem 0x23f8) >>> 3)=p.grouped := by
  simp only [SignMachine.raw,Wire.Parts.grouped,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.reducePow,h.c0,h.c1,h.c2,h.c3]

theorem Fields.guard {s : MachineState} {p : Wire.Parts} (h : Fields s p) :
    BitVec.ult 54 (guardValue s) = decide (¬Counters.packable p.grouped) := by
  rw [guardValue,guard_ok,h.raw]

theorem Fields.rank {s : MachineState} {p : Wire.Parts} (h : Fields s p) (ok : Counters.packable p.grouped) :
    rankValue s = BitVec.ofNat 64 (Counters.word p.grouped) := by
  rw [rankValue,mixed_eq _ _ _ _ (h.raw ▸ ok),h.raw]
end ShrincsGolfCandidate.V3.Compact2941.SignMachine

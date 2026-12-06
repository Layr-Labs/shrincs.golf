import ShrincsGolfCandidate.Caps2833.WireDecodeQuotientMath
import ShrincsGolfCandidate.Caps2833.WireDecodeQuotaSimplexABI

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WireQuotaJoin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Cost WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 8192
abbrev rank (r : Bool) (raw : Raw) := after (WireDecodeBuckets.baseValue raw r) (bs r)
abbrev digits (r : Bool) (raw : Raw) := WireDecodeBuckets.rems r (WireDecodeBuckets.baseValue raw r)
abbrev material (r : Bool) (raw : Raw) := assemble r (readPlane raw)

theorem complete {p : Nat} {s t : MachineState} {r : Bool} {raw : Raw}
    (h : WireQuota.Input p r raw s) (sys : WireFront.Sys s t) (f : MemEqOutside (WireQuota.writes p) s t)
    (qs : WireDecodeQuotients.pairs t (material r raw)) (good : rank r raw<simplexRadix)
    (out : WireQuotaSimplex.accepted t r (rank r raw) (digits r raw)) :
    WireDecodeTail.prepared t r (material r raw) := by
  obtain ⟨pc,out12,out11,data⟩:=out
  have st : t.getReg .x2=BitVec.ofNat 64 p := (sys Reg.x2 (by decide)).trans h.sp
  have saved := (WireFront.route_keep h.lower h.upper (WireFront.fromQuota f)).trans h.route
  have route : t.getMem (t.getReg .x2+8)=.ofNat 64 (routeN r) := by
    rw [st]
    exact (congrArg t.getMem (show (BitVec.ofNat 64 p)+(8 : Word)=BitVec.ofNat 64 (p+8) from (BitVec.ofNat_add ..).symm)).trans saved
  refine ⟨pc,out12,out11,route,preserve_nodes h.lower f h.nodes,?_⟩
  intro i
  exact ⟨(qs i).1,(qs i).2,(data i).trans (congrArg (BitVec.ofNat 64) (WireDecodeBuckets.counter_agree r raw i good))⟩

private theorem map_test (A B X Y Z : Prop) [Decidable A] [Decidable B] (iff : A↔B) (lift : A→X→Y)
    (test : if A then X else Z) : if B then Y else Z := by
  by_cases a:A
  · rw [if_pos a] at test;rw [if_pos (iff.mp a)];exact lift a test
  · rw [if_neg a] at test;rw [if_neg (mt iff.mpr a)];exact test

-- Keep arithmetic symbolic while transporting a conditional proposition.
attribute [local irreducible] F5Caps2833.Wire.Cost.after F5Caps2833.Wire.readPlane
attribute [local irreducible] F5Caps2833.Wire.assemble WireDecodeBuckets.baseValue

theorem criterion (r : Bool) (raw : Raw) (caps : WireDecodeQuotients.under r raw) :
    (rank r raw<simplexRadix) ↔ WireQuota.valid r raw :=
  ⟨fun small=>⟨(WireDecodeBuckets.fits_agree r raw).mp small,caps⟩,fun valid=>(WireDecodeBuckets.fits_agree r raw).mpr valid.1⟩

attribute [local irreducible] ite
set_option diagnostics true in
theorem decide_end {p : Nat} {s t : MachineState} {r : Bool} {raw : Raw}
    (h : WireQuota.Input p r raw s) (caps : WireDecodeQuotients.under r raw)
    (sys : WireFront.Sys s t) (f : MemEqOutside (WireQuota.writes p) s t)
    (qs : WireDecodeQuotients.pairs t (material r raw))
    (out : if rank r raw<simplexRadix then WireQuotaSimplex.accepted t r (rank r raw) (digits r raw) else t.pc=0x228c#64) :
    if WireQuota.valid r raw then WireDecodeTail.prepared t r (material r raw) else t.pc=0x228c#64 := by
  let c := map_test (rank r raw<simplexRadix) (WireQuota.valid r raw)
    (WireQuotaSimplex.accepted t r (rank r raw) (digits r raw)) (WireDecodeTail.prepared t r (material r raw)) (t.pc=0x228c#64)
    (criterion r raw caps) (complete h sys f qs) out
  exact c
#print axioms complete
#print axioms decide_end
end ShrincsGolfCandidate.Caps2833.WireQuotaJoin

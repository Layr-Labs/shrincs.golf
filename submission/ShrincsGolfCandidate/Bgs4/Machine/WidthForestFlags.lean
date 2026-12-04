import ShrincsGolfCandidate.Bgs4.Machine.WidthForestRouted
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthForestRouted
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Codebook CodebookHelpers
open WidthForestPaths WidthForestCall
open WidthRoute (SignFlags VerifyFlags routeMem)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

/-- One complete entry from the verifier's original forest-loop callsite. In the final
owner transition (row zero), the physical assembly emits all six authentication flags. -/
theorem verify (p : BitVec 119) (fs : List Bool) (l : Row) (r : Fin BGS_N) (s : MachineState)
    (pc : s.pc=0x10b0#64) (digit : s.getReg .x10=BitVec.ofNat 64 r.val)
    (row : s.getReg .x8=BitVec.ofNat 64 l.val) (idx : s.getReg .x20=BitVec.ofNat 64 fs.length)
    (cap : fs.length+13≤184) (dp : BgsDpTableAt s) (init : VerifyFlags p fs s) :
    ∃ k c t,k≤968 ∧ c≤968 ∧ Steps WidthImages.verifyImage s k c t ∧ t.pc=0x10b4#64 ∧
      RegsPreserved clob s t ∧ MemEqOutside routeMem s t ∧ Digits r t ∧ VerifyFlags p (fs++suffix l r) t := by
  apply routed_bgs false WidthRoute.verCursor WidthRoute.verifyEffect WidthRoute.verifyEmitter (VerifyFlags p)
    _ (fun _ => WidthRoute.verifyFlags_frame) WidthRoute.verifyFlags_append fs l r s pc digit row idx cap dp init
  intro _ _ hv;rw [hv.2.1];exact WidthBits.lanes_le_length _

/-- The same forest transition writes the signing serializer's byte-per-node mask. -/
theorem sign (fs : List Bool) (l : Row) (r : Fin BGS_N) (s : MachineState)
    (pc : s.pc=0x1114#64) (digit : s.getReg .x10=BitVec.ofNat 64 r.val)
    (row : s.getReg .x8=BitVec.ofNat 64 l.val) (idx : s.getReg .x20=BitVec.ofNat 64 fs.length)
    (cap : fs.length+13≤184) (dp : BgsDpTableAt s) (init : SignFlags fs s) :
    ∃ k c t,k≤968 ∧ c≤968 ∧ Steps WidthImages.signImage s k c t ∧ t.pc=0x1118#64 ∧
      RegsPreserved clob s t ∧ MemEqOutside routeMem s t ∧ Digits r t ∧ SignFlags (fs++suffix l r) t :=
  routed_bgs true (fun _ => 0) WidthRoute.signEffect WidthRoute.signEmitter SignFlags
    (fun _ => Nat.zero_le _) WidthRoute.signFlags_frame WidthRoute.signFlags_append fs l r s pc digit row idx cap dp init

#print axioms sign
#print axioms verify
end ShrincsGolfCandidate.Bgs4.Machine.WidthForestRouted

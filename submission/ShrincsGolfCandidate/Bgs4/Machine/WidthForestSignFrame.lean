import ShrincsGolfCandidate.Bgs4.Machine.WidthForestFlags
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignTrial
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthForestSignFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Codebook CodebookHelpers
open WidthForestRouted WidthForestCall WidthForestPaths WidthRoute WidthSignTrial
open private effect emitter maskFrame digitFrame from ShrincsGolfCandidate.Bgs4.Machine.WidthSignTrial
set_option maxHeartbeats 600000

/-- The signer only writes seven decoded bytes and its isolated mask buffer.
This form is usable while the raw signature node high bits are still under construction. -/
theorem run (fs : List Bool) (l : Row) (r : Fin BGS_N) (s : MachineState)
    (pc : s.pc=0x1114#64) (digit : s.getReg .x10=BitVec.ofNat 64 r.val)
    (row : s.getReg .x8=BitVec.ofNat 64 l.val) (idx : s.getReg .x20=BitVec.ofNat 64 fs.length)
    (cap : fs.length+13≤184) (dp : BgsDpTableAt s) (init : SignFlags fs s) :
    ∃ k c t,k≤968 ∧ c≤968 ∧ Steps WidthImages.signImage s k c t ∧ t.pc=0x1118#64 ∧
      RegsPreserved clob s t ∧ MemEqOutside maskMem s t ∧ WidthForestRouted.Digits r t ∧ SignFlags (fs++suffix l r) t := by
  let V := fun xs t => SignFlags xs t ∧ MemEqOutside maskMem s t
  have keep : ∀ {xs u t},xs.length≤184 → MemEqOutside decodeWotsMem u t → V xs u → V xs t :=
    fun bound frm h => ⟨signFlags_frame bound frm h.1,h.2.trans (digitFrame frm)⟩
  have add : ∀ {xs ys u t},xs.length+ys.length≤184 → V xs u → effect u xs.length ys t → V (xs++ys) t :=
    fun bound h e => ⟨signFlags_append bound h.1 e.1,h.2.trans (maskFrame e.2)⟩
  obtain ⟨k,c,t,kb,cb,P,p,R,_,ds,flags,frame⟩ := routed_bgs true (fun _ => 0) effect emitter V
    (fun _ => Nat.zero_le _) keep add fs l r s pc digit row idx cap dp ⟨init,fun _ _ => rfl⟩
  exact ⟨k,c,t,kb,cb,P,p,R,frame,ds,flags⟩
#print axioms run
end ShrincsGolfCandidate.Bgs4.Machine.WidthForestSignFrame

import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireCtrFields
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireStart
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireResult
namespace ShrincsGolfCandidate.Sparse2928.SignWireComplete
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open SignWireState
set_option maxRecDepth 20000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 30000
shrincs_block pop := pathRun {} Images.signImage 0x2e50 6 0x2e3c (pin SymState.init .x2 stack)
shrincs_block back := pathRun {} Images.signImage 0x2e9c 1 0x2e50 (pin SymState.init .x1 0x2e9c)

theorem write (s : MachineState) (w : Wire.Signature) (head:s.pc=0x2e84)
    (sp:s.getReg .x2=SignWireReturn.wrapperSP) (out:s.getReg .x8=80) (ret:s.getMem 0xfffde8=0x1014)
    (raw:Raw s w) (pad:w.extractLsb' 23422 2=0) :
    ∃ k c t,Steps Images.signImage s k c t ∧ k≤44500 ∧ c≤44500 ∧ SignWireReturn.GoodEnd t w := by
  obtain ⟨k0,c0,v,p0,kb0,cb0,l0,acc0,w0,save0⟩:=SignWireStart.start s w head sp out ret raw
  obtain ⟨k1,c1,y,p1,kb1,cb1,l1,acc1,fr1⟩:=SignWireRows.full v w w0 l0 acc0
  have hdr:SignWireCounter.Header y 0:=⟨l1.pc,l1.bitpos,l1.out,l1.ctr,l1.sp⟩
  obtain ⟨z,p2,acc2,e⟩:=SignWireCounter.allFields y w hdr (w0.frame fr1) acc1
  have saved:=SignWireStart.saves_frame (SignWireStart.saves_frame save0 fr1) e.frame
  have packed:=written_buffer z w pad acc2
  let u:=pop.res.toState z
  have p3:=path_steps pop (s:=z) trivial (pin_entry (init_entry z e.pc) e.sp)
  have uR:u.getReg .x1=0x2e9c:=saved.caller
  have p4:=path_steps back (s:=u) trivial (pin_entry (init_entry u rfl) uR)
  let v':=back.res.toState u
  have outPtr:v'.getReg .x8=80 := saved.out
  obtain ⟨k2,c2,t,p5,kb2,cb2,done⟩:=SignWireReturn.run v' w rfl rfl outPtr saved.ret packed
  exact ⟨_,_,t,(((((p0.trans p1).trans p2).trans p3).trans p4).trans p5),by change _+5+1+_≤_ ;omega,
    by change _+5+1+_≤_ ;omega,done⟩

theorem nodes (s : MachineState) (p : Wire.Decoded) (head:s.pc=0x2e84)
    (sp:s.getReg .x2=SignWireReturn.wrapperSP) (out:s.getReg .x8=80) (ret:s.getMem 0xfffde8=0x1014)
    (raw:Raw s (Wire.encodeNodes p)) :
    ∃ k c t,Steps Images.signImage s k c t ∧ k≤44500 ∧ c≤44500 ∧ SignWireReturn.GoodEnd t (Wire.encodeNodes p) := by
  apply write s _ head sp out ret raw
  rw [←Wire.pad_eq]
  change (Wire.view (Wire.view.symm (_,0))).2=0
  rw [Equiv.apply_symm_apply]
end ShrincsGolfCandidate.Sparse2928.SignWireComplete
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireComplete.write
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireComplete.nodes

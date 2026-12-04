import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperIssue22
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperLeafQuery

namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperPacket22
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open VerifyUpperBlocks VerifyUpperLeafQuery
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

theorem run (ans:Tape) (i:Nat) (s:MachineState) (l leaf:Nat) (tree:Word) (f:Fin 22→Node129)
    (hl:l<4) (hi:leaf<1024) (h:Ready s l leaf 22 tree f) :
    ∃ k c t, Trace Images.verifyImage ans i s k c 6 1 t ∧ k≤305 ∧ c≤1085 ∧
      Done s t (ans i (Frames.leafRequest l leaf tree f)) := by
  let u:=VerifyUpperIssue22.initBlock.res.toState s
  obtain ⟨prep,up,mask,ix,srcp,dstp,ur,um⟩:=VerifyUpperIssue22.start s h.pc h.stack h.len
  have count:u.getReg .x23=22 := (ur.regs _ (by decide)).trans h.len
  have val (j:Fin 22):VerifyUpperRound.endpoint u j.val (f j) := h.values j
  have positions (j:Fin 22): VerifyUpperLeaf22.slot j.val 0=VerifyUpperStore.slot j.val ∧
      VerifyUpperLeaf22.slot j.val 1=VerifyUpperStore.slot j.val+8 ∧
      VerifyUpperLeaf22.slot j.val 2=VerifyUpperStore.slot j.val+16 := by revert j;decide +kernel
  let v:=VerifyUpperLeaf22.loop.res.toState u
  obtain ⟨copy,packed⟩:=VerifyUpperLeaf22.run u f up mask ix srcp dstp count
    (fun j=>by rw [(positions j).1];exact (val j).1)
    (fun j=>by rw [(positions j).2.1];exact (val j).2.1)
    (fun j=>by rw [(positions j).2.2];exact (val j).2.2)
  have vr (r:Reg) (hr:VerifyUpperLeaf22.held r=true) (hu:r∉[Reg.x5,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]):
      v.getReg r=s.getReg r := (packed.regs r hr).trans (ur.regs r hu)
  let y:=VerifyUpperIssue22.issue.res.toState v
  obtain ⟨nk,issue,nkb,fetchE,service,srcR,lenR,dstR,yr,yf⟩:=VerifyUpperIssue22.request v packed.pc
    ((vr _ rfl (by decide)).trans h.stack) ((vr _ rfl (by decide)).trans h.len)
  have leafReg : v.getReg .x13=s.getReg .x13 := (packed.regs _ rfl).trans rfl
  have header : ((v.getReg .x10 <<< (40:Nat))+(v.getReg .x13+v.getReg .x21))+256=
       Frames.header (Frames.base 0 1 l leaf 0 0) (wotsTopMask f) := by
    rw [packed.mask,leafReg,h.leaf,(vr _ rfl (by decide)).trans h.layer]
    exact VerifyUpperLeafQuery.header l leaf _ hl hi
  have eq:=hash_eq y l leaf tree f srcR lenR (by
    intro k
    apply (VerifyUpperIssue22.words v k).trans
    fin_cases k
    · exact header
    · exact (vr _ rfl (by decide)).trans h.tree
    · exact packed.low 0
    · exact packed.high 0
    · exact packed.low 1
    · exact packed.high 1
    · exact packed.low 2
    · exact packed.high 2
    · exact packed.low 3
    · exact packed.high 3
    · exact packed.low 4
    · exact packed.high 4
    · exact packed.low 5
    · exact packed.high 5
    · exact packed.low 6
    · exact packed.high 6
    · exact packed.low 7
    · exact packed.high 7
    · exact packed.low 8
    · exact packed.high 8
    · exact packed.low 9
    · exact packed.high 9
    · exact packed.low 10
    · exact packed.high 10
    · exact packed.low 11
    · exact packed.high 11
    · exact packed.low 12
    · exact packed.high 12
    · exact packed.low 13
    · exact packed.high 13
    · exact packed.low 14
    · exact packed.high 14
    · exact packed.low 15
    · exact packed.high 15
    · exact packed.low 16
    · exact packed.high 16
    · exact packed.low 17
    · exact packed.high 17
    · exact packed.low 18
    · exact packed.high 18
    · exact packed.low 19
    · exact packed.high 19
    · exact packed.low 20
    · exact packed.high 20
    · exact packed.low 21
    · exact packed.high 21
    · rfl
    · rfl
    )
  let a:=ans i (Frames.leafRequest l leaf tree f)
  let t:=writeHash y a
  have valid:hashArgumentsValid y=true := by unfold hashArgumentsValid;rw [srcR,lenR,dstR];decide
  have event:Trace Images.verifyImage ans i y 1 (ORACLE_QUERY_RISCV_CYCLES*6) 6 1 t :=
    Trace.oneHash fetchE service valid eq (by change 5<6;decide)
  have tr:=Trace.ordinary ((prep.trans copy).trans issue) event
  have read:=writeHash_words y a 0xffe838 dstR
  refine ⟨_,_,t,tr,?_,?_,⟨rfl,(read _).trans (by rfl),(read _).trans (by rfl),?_,?_⟩⟩
  · change 1+(5+242+nk)≤305;omega
  · change 5+242+nk+780≤1085;omega
  · intro r hr
    change y.getReg r=s.getReg r
    have keep:r∉[Reg.x5,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]:=of_decide_eq_true hr
    apply (yr.regs r keep).trans (vr r ?_ keep)
    cases r <;> first | cases (show false=true from hr) | rfl
  · intro ad ha
    apply (writeHash_frame_outside y a ad 0xffe838 dstR (by decide) (by change ad.toNat<0xffe838 ∨ 0xffe850<ad.toNat;omega)).trans
    apply (yf ad (by change ad.toNat<0xffe858 ∨ 0xffe9d8≤ad.toNat;omega)).trans
    exact (packed.mem ad (by omega)).trans rfl

end ShrincsGolfCandidate.Sparse2928.VerifyUpperPacket22
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperPacket22.run

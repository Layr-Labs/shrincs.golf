import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignCrownFrame
namespace ShrincsGolfCandidate.Sparse2928.SignCrownComplete
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign
open SignCrownFrame
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000
abbrev W:=BitVec.ofNat 64
structure Input (s:MachineState) (sk:SecretKey) (r:BitVec 128) (f:Nat) (pos:Position) (i:Fin 64)
    (roots:Table) (openings:List Node129):Prop where
  pc:s.pc=0x1f24
  stack:s.getReg .x2=0xffa9c0
  buffer:s.getReg .x22=0xffdc98
  reader:s.getReg .x23=0xffdf98
  output:s.getReg .x26=0xffe178
  position:s.getMem 0xffdf98=W pos.val
  owner:s.getWord32 0xffdfa0=BitVec.ofNat 32 i.val
  rootPtr:s.getMem 0xffa9d0=0xffe0d8
  returnPc:s.getMem 0xffded8=0x29b4
  leaves:SignCrownReduce.Nodes s 64 roots
  fixed:SignController.Static s sk r f
  size:openings.length=54
  nodes(j:Fin 180):j.val<54→SignHtWalk.Stored s j (outputNode openings j)
  counters(j:Fin 4):s.getWord32 (SignWotsCall.addr j)=0

private theorem returned (v:MachineState) (pos:Position) (i:Fin 64) (bottom:Node)
    (st:SignCrownLevel.Level v i (W pos.val) 6)
    (dst:v.getMem 0xffa9d0=0xffe0d8) (ret:v.getMem 0xffded8=0x29b4)
    (roots:SignCrownParents.atNode v 0 (Frames.asWide bottom)):
    SignForestReturn.Input v pos bottom:=⟨st.pc,st.common.stack,dst,ret,st.common.position,roots 0,roots 1,roots 2⟩

theorem run (h:Hash) (off:Nat) (s:MachineState) (sk:SecretKey) (r:BitVec 128) (f:Nat) (pos:Position) (i:Fin 64)
    (roots:Table) (openings:List Node129) (narrow:∀j,Narrow (roots j)) (ins:Input s sk r f pos i roots openings):
    let y:Node129×List Node129:=model h (W pos.val) roots i
    ∃t,Trace Images.signImage (fun _=>h) off s 2511 10638 63 63 t ∧ SignController.Header t pos 0 ∧
      SignController.Partial t sk r f ⟨y.1,openings++y.2,fun _=>0⟩ 60:=by
  intro y
  let a:=W pos.val
  obtain ⟨u,setup,st,us⟩:=SignCrownLevel.start s i a ins.pc ins.stack ins.buffer ins.reader ins.output ins.position ins.owner
  have table:SignCrownReduce.Nodes u 64 roots:=fun j hj k=>(us _).trans (ins.leaves j hj k)
  obtain ⟨v,tree,endLevel,table',stored⟩:=SignCrownReduce.run (fun _=>h) off u i a roots st table 6 (by decide)
  have mem(addr:Word)(ha:outside addr):v.getMem addr=s.getMem addr:=(stored.mem addr ha.1 (fun l _=>ha.2 l)).trans (us addr)
  have typed:y=(SignCrownReduce.row (fun _=>h) off a roots 6 0,SignCrownMeaning.auth h off a roots i.val 0 6):=SignCrownMeaning.result h off a roots i
  have rootWords:SignCrownParents.atNode v 0 (SignCrownReduce.row (fun _=>h) off a roots 6 0):=table' 0 (by decide)
  let bottom:=node129To128 y.1
  have rootEq:y.1=Frames.asWide bottom:=(narrow_reset _ (merkle_narrow h 6 0 a 0 6 i.val roots (Or.inr rfl) narrow).1).symm
  have value:SignCrownReduce.row (fun _=>h) off a roots 6 0=Frames.asWide bottom:=(congrArg Prod.fst typed).symm.trans rootEq
  rw [value] at rootWords
  have rh:=returned v pos i bottom endLevel ((mem _ positions.1).trans ins.rootPtr) ((mem _ positions.2.1).trans ins.returnPc) rootWords
  have length:(openings++y.2).length=60:=by rw [List.length_append,ins.size,typed];exact congrArg (54+·) (SignCrownMeaning.size h off a roots i)
  have fields:=SignCrownFrame.fields h off i a roots narrow openings ins.size s v ins.nodes mem (fun l=>stored.auth l l.isLt)
  obtain ⟨t,returnSteps,head,acc⟩:=SignForestReturn.controller v pos bottom sk r f (openings++y.2) rh
    (unchanged mem ins.fixed) length fields (counters mem ins.counters)
  have path:=((Trace.ordinary setup tree).trans (Trace.ofSteps returnSteps))
  have rewriteAcc:(⟨Frames.asWide bottom,openings++y.2,fun _=>0⟩:Acc)=⟨y.1,openings++y.2,fun _=>0⟩:=congrArg (fun n:Node129=>(⟨n,openings++y.2,fun _=>0⟩:Acc)) rootEq.symm
  exact ⟨t,path,head,rewriteAcc▸acc⟩
end ShrincsGolfCandidate.Sparse2928.SignCrownComplete
#print axioms ShrincsGolfCandidate.Sparse2928.SignCrownComplete.run

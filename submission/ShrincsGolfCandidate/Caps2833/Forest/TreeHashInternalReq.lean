import ShrincsGolfCandidate.Caps2833.Forest.TreeChildRequest
import ShrincsGolfCandidate.Caps2833.Forest.SignerTopStore

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
structure InternalInput (s:MachineState) (n:Fin 5) (p tag x y:Nat) : Prop where
 stack:s.getReg .x2=scratch n
 loc:s.getReg .x22=0x1b00d8#64
 position:s.getMem 0x1b00d8#64=w p
 tagWord:s.getMem (addr n 8)+s.getMem (addr n 24)+((s.getMem (addr n 16) <<< 32) >>> 9)+16#64=w tag
 xl:s.getMem (addr n 152)=nodeLo x
 xm:s.getMem (addr n 160)=nodeMiddle x false
 xh:s.getMem (addr n 168)=nodeHigh x false
 yl:s.getMem (addr n 176)=nodeLo y
 ym:s.getMem (addr n 184)=nodeMiddle y false
 yh:s.getMem (addr n 192)=nodeHigh y false

theorem internal_request (s:MachineState) (n:Fin 5) (p tag x y:Nat) (pc:s.pc=0x39f0#64) (env:InternalInput s n p tag x y) :
 SimRun signImage s (qQuery (nodeQuery p tag x y false)) 28
 (fun t ans c=>t=writeHash (internalReq s) ans ∧ c=⟨28,27+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
 obtain ⟨sp,ptr,pos,tagged,xl,xm,xh,yl,ym,yh⟩:=env
 have steps : Steps signImage s 27 27 (internalReq s) := by
  apply internalReq_steps s pc
  let facts (j:Fin 5):SignerTop.Facts:=[(.x2,scratch j),(.x22,0x1b00d8#64)]
  have check:∀j:Fin 5,internalReqSym.res.st.obl.all (SignerTop.checkOb (facts j))=true:=by decide +kernel
  exact SignerTop.valid s _ (SignerTop.holds_cons sp (SignerTop.holds_cons ptr (SignerTop.holds_nil _))) _ (check n)
 have fetching : fetch signImage (internalReq s)=some (.base .ECALL) :=
   (CodeAt.fetch (Signer.Code.codeAt 2711 [0x73#32] (by decide) (by decide +kernel)) _ (by rfl)).trans rfl
 have zero : (internalReq s).getReg .x5=0#64:=rfl
 have source : (internalReq s).getReg .x10=addr n 264 := by change s.getReg .x2+_= _; rw [sp];rfl
 have len : (internalReq s).getReg .x11=64#64:=rfl
 have target : (internalReq s).getReg .x12=addr n 96 := by change s.getReg .x2+_=_;rw [sp];rfl
 obtain ⟨al,room,dal,droom,bound⟩:=ranges (dst:=96) (by decide) n
 have ok:=hashArgumentsValid_of (internalReq s) (addr n 264) (addr n 96) 1 source len target (by decide) al room dal droom
 apply node_query_run steps fetching zero ok p tag x y false source len al bound
 constructor
 · have obs:=observe (s:=s) n sp ptr internalReqSym.res 0 7 (by decide +kernel)
   have value:(indexed internalReqSym.res.st.mem 7).eval s=w tag := by
    simpa [internalReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,w,BitVec.add_assoc] using tagged
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value
 · have obs:=observe (s:=s) n sp ptr internalReqSym.res 8 6 (by decide +kernel)
   have value:(indexed internalReqSym.res.st.mem 6).eval s=w p := by
    simpa [internalReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,w,BitVec.add_assoc] using pos
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value
 · have obs:=observe (s:=s) n sp ptr internalReqSym.res 16 5 (by decide +kernel)
   have value:(indexed internalReqSym.res.st.mem 5).eval s=nodeLo x := by
    simpa [internalReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,w,BitVec.add_assoc] using xl
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value
 · have obs:=observe (s:=s) n sp ptr internalReqSym.res 24 4 (by decide +kernel)
   have value:(indexed internalReqSym.res.st.mem 4).eval s=nodeMiddle x false := by
    simpa [internalReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,w,BitVec.add_assoc] using xm
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value
 · have obs:=observe (s:=s) n sp ptr internalReqSym.res 32 3 (by decide +kernel)
   have value:(indexed internalReqSym.res.st.mem 3).eval s=nodeLo y := by
    simpa [internalReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,w,BitVec.add_assoc] using yl
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value
 · have obs:=observe (s:=s) n sp ptr internalReqSym.res 40 2 (by decide +kernel)
   have value:(indexed internalReqSym.res.st.mem 2).eval s=nodeMiddle y false := by
    simpa [internalReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,w,BitVec.add_assoc] using ym
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value
 · have obs:=observe (s:=s) n sp ptr internalReqSym.res 48 1 (by decide +kernel)
   have value:(indexed internalReqSym.res.st.mem 1).eval s=nodeHigh x false := by
    simpa [internalReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,w,BitVec.add_assoc] using xh
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value
 · have obs:=observe (s:=s) n sp ptr internalReqSym.res 56 0 (by decide +kernel)
   have value:(indexed internalReqSym.res.st.mem 0).eval s=nodeHigh y false := by
    simpa [internalReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,w,BitVec.add_assoc] using yh
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value

#print axioms internal_request
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
structure LeafInput (s:MachineState) (n:Fin 5) (p tag x y:Nat) : Prop where
 stack:s.getReg .x2=scratch n
 loc:s.getReg .x22=0x1b00d8#64
 position:s.getMem 0x1b00d8#64=w p
 tagWord:s.getReg .x16+s.getReg .x20+8#64=w tag
 xl:s.getReg .x28=nodeLo x
 xm:s.getReg .x29=nodeMiddle x false
 xh:s.getReg .x7=nodeHigh x false
 yl:s.getReg .x15=nodeLo y
 ym:s.getReg .x24=nodeMiddle y false
 yh:s.getReg .x13=nodeHigh y false

theorem leaf_request (s:MachineState) (n:Fin 5) (p tag x y:Nat) (pc:s.pc=0x3c88#64) (env:LeafInput s n p tag x y) :
 SimRun signImage s (qQuery (nodeQuery p tag x y false)) 16
 (fun t ans c=>t=writeHash (leafReq s) ans ∧ c=⟨16,15+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
 obtain ⟨sp,ptr,pos,tagged,xl,xm,xh,yl,ym,yh⟩:=env
 have steps : Steps signImage s 15 15 (leafReq s) := by
  apply leafReq_steps s pc
  let facts (j:Fin 5):SignerTop.Facts:=[(.x2,scratch j),(.x22,0x1b00d8#64)]
  have check:∀j:Fin 5,leafReqSym.res.st.obl.all (SignerTop.checkOb (facts j))=true:=by decide +kernel
  exact SignerTop.valid s _ (SignerTop.holds_cons sp (SignerTop.holds_cons ptr (SignerTop.holds_nil _))) _ (check n)
 have fetching : fetch signImage (leafReq s)=some (.base .ECALL) :=
   (CodeAt.fetch (Signer.Code.codeAt 2865 [0x73#32] (by decide) (by decide +kernel)) _ (by rfl)).trans rfl
 have zero : (leafReq s).getReg .x5=0#64:=rfl
 have source : (leafReq s).getReg .x10=addr n 264 := by change s.getReg .x2+_= _; rw [sp];rfl
 have len : (leafReq s).getReg .x11=64#64:=rfl
 have target : (leafReq s).getReg .x12=addr n 200 := by change s.getReg .x2+_=_;rw [sp];rfl
 obtain ⟨al,room,dal,droom,bound⟩:=ranges (dst:=200) (by decide) n
 have ok:=hashArgumentsValid_of (leafReq s) (addr n 264) (addr n 200) 1 source len target (by decide) al room dal droom
 apply node_query_run steps fetching zero ok p tag x y false source len al bound
 constructor
 · have obs:=observe (s:=s) n sp ptr leafReqSym.res 0 7 (by decide +kernel)
   have value:(indexed leafReqSym.res.st.mem 7).eval s=w tag := by
    simpa only [leafReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,BitVec.zero_add,BitVec.add_zero,BitVec.add_assoc] using tagged
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value
 · have obs:=observe (s:=s) n sp ptr leafReqSym.res 8 6 (by decide +kernel)
   have value:(indexed leafReqSym.res.st.mem 6).eval s=w p := by
    simpa only [leafReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,BitVec.zero_add,BitVec.add_zero,BitVec.add_assoc] using pos
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value
 · have obs:=observe (s:=s) n sp ptr leafReqSym.res 16 5 (by decide +kernel)
   have value:(indexed leafReqSym.res.st.mem 5).eval s=nodeLo x := by
    simpa only [leafReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,BitVec.zero_add,BitVec.add_zero,BitVec.add_assoc] using xl
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value
 · have obs:=observe (s:=s) n sp ptr leafReqSym.res 24 4 (by decide +kernel)
   have value:(indexed leafReqSym.res.st.mem 4).eval s=nodeMiddle x false := by
    simpa only [leafReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,BitVec.zero_add,BitVec.add_zero,BitVec.add_assoc] using xm
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value
 · have obs:=observe (s:=s) n sp ptr leafReqSym.res 32 3 (by decide +kernel)
   have value:(indexed leafReqSym.res.st.mem 3).eval s=nodeLo y := by
    simpa only [leafReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,BitVec.zero_add,BitVec.add_zero,BitVec.add_assoc] using yl
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value
 · have obs:=observe (s:=s) n sp ptr leafReqSym.res 40 2 (by decide +kernel)
   have value:(indexed leafReqSym.res.st.mem 2).eval s=nodeMiddle y false := by
    simpa only [leafReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,BitVec.zero_add,BitVec.add_zero,BitVec.add_assoc] using ym
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value
 · have obs:=observe (s:=s) n sp ptr leafReqSym.res 48 1 (by decide +kernel)
   have value:(indexed leafReqSym.res.st.mem 1).eval s=nodeHigh x false := by
    simpa only [leafReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,BitVec.zero_add,BitVec.add_zero,BitVec.add_assoc] using xh
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value
 · have obs:=observe (s:=s) n sp ptr leafReqSym.res 56 0 (by decide +kernel)
   have value:(indexed leafReqSym.res.st.mem 0).eval s=nodeHigh y false := by
    simpa only [leafReqSym.res,indexed,E.eval,Addr.eval,BinOp.eval,sp,ptr,addr,BitVec.zero_add,BitVec.add_zero,BitVec.add_assoc] using yh
   simpa only [w,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using obs.trans value

#print axioms leaf_request
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

theorem leaf (s:MachineState) (n:Fin 5) (p tag x y:Nat) (pc:s.pc=0x3c88#64) (env:LeafInput s n p tag x y)
 (const:Constants s) (out:s.getReg .x19=w (dest n)):
 SimRun signImage s (qQuery (nodeQuery p tag x y false)) 35 (fun t ans fee=>
 t.pc=0x3d14#64 ∧ NodeAt t (w (dest n)) (project false ans) ∧ RegsPreserved changed s t ∧
 MemEqOutside (frame n 200) s t ∧ fee=⟨35,46+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
 apply (leaf_request s n p tag x y pc env).then_steps_var (M:=19)
 rintro u ans c ⟨rfl,rfl⟩ _
 let t:=writeHash (leafReq s) ans
 have keep:RegsPreserved changed s t := by
  intro r hr
  rw [show t.getReg r=(leafReq s).getReg r from writeHash_getReg _ _ _]
  exact SymState.regsPreserved (st:=leafReqSym.res.st) (by decide) s _ r hr
 have startMem : MemEqOutside (reqFrame n) s (leafReq s) := by
  have check:∀j:Fin 5,leafReqSym.res.st.mem.all (inStackRange (scratch j) (stack j+264) (stack j+328))=true:=by decide +kernel
  exact stack_frame s _ _ _ env.stack _ _ (check n)
 have dst:(leafReq s).getReg .x12=addr n 200:=by change s.getReg .x2+_= _;rw [env.stack];rfl
 have before:MemEqOutside (prior n 200) s t := before_frame startMem (hash_frame _ ans n 200 (by decide) dst)
 have raw:=writeHash_getMem_words (leafReq s) ans
 rw [dst] at raw
 obtain ⟨a,b,c,e⟩:=raw
 have b':t.getMem (addr n 208)=wordAt ans 1:=by simpa [addr,BitVec.add_assoc,w,t,wordAt] using b
 have c':t.getMem (addr n 216)=wordAt ans 2:=by simpa [addr,BitVec.add_assoc,w,t,wordAt] using c
 have e':t.getMem (addr n 224)=wordAt ans 3:=by simpa [addr,BitVec.add_assoc,w,t,wordAt] using e
 have back:t.pc=0x3cc8#64:=by rw [show t.pc=(leafReq s).pc+4 from writeHash_pc _ _];rfl
 obtain ⟨reduce,rpc,whereOut,lo,mid,high,pres,mem⟩:=leaf_projection t n back ((keep .x2 (by decide)).trans env.stack)
  ((keep .x23 (by decide)).trans const.factor) ans a b' c' e' ((keep .x19 (by decide)).trans out)
 obtain ⟨store,done,node,last,frameOut⟩:=leaf_store (leafProj t) n rpc whereOut
  ((pres _ (by decide)).trans ((keep _ (by decide)).trans const.mask)) ans lo mid high
 refine ⟨19,31,leafOut (leafProj t),le_rfl,reduce.trans store,done,node,?_,?_,rfl⟩
 · exact fun i hi=>(last i hi).trans ((pres i hi).trans (keep i hi))
 · exact full_frame (fun q hq=>(mem q).trans (before q hq)) frameOut
#print axioms leaf

theorem internal (s:MachineState) (n:Fin 5) (p tag x y:Nat) (pc:s.pc=0x39f0#64) (env:InternalInput s n p tag x y)
 (const:Constants s) (out:s.getMem (addr n 32)=w (dest n)):
 SimRun signImage s (qQuery (nodeQuery p tag x y false)) 49 (fun t ans fee=>
 t.pc=0x3d14#64 ∧ NodeAt t (w (dest n)) (project false ans) ∧ RegsPreserved changed s t ∧
 MemEqOutside (frame n 96) s t ∧ fee=⟨49,60+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
 apply (internal_request s n p tag x y pc env).then_steps_var (M:=21)
 rintro u ans c ⟨rfl,rfl⟩ _
 let t:=writeHash (internalReq s) ans
 have keep:RegsPreserved changed s t := by
  intro r hr
  rw [show t.getReg r=(internalReq s).getReg r from writeHash_getReg _ _ _]
  exact SymState.regsPreserved (st:=internalReqSym.res.st) (by decide) s _ r hr
 have startMem : MemEqOutside (reqFrame n) s (internalReq s) := by
  have check:∀j:Fin 5,internalReqSym.res.st.mem.all (inStackRange (scratch j) (stack j+264) (stack j+328))=true:=by decide +kernel
  exact stack_frame s _ _ _ env.stack _ _ (check n)
 have dst:(internalReq s).getReg .x12=addr n 96:=by change s.getReg .x2+_= _;rw [env.stack];rfl
 have before:MemEqOutside (prior n 96) s t := before_frame startMem (hash_frame _ ans n 96 (by decide) dst)
 have raw:=writeHash_getMem_words (internalReq s) ans
 rw [dst] at raw
 obtain ⟨a,b,c,e⟩:=raw
 have b':t.getMem (addr n 104)=wordAt ans 1:=by simpa [addr,BitVec.add_assoc,w,t,wordAt] using b
 have c':t.getMem (addr n 112)=wordAt ans 2:=by simpa [addr,BitVec.add_assoc,w,t,wordAt] using c
 have e':t.getMem (addr n 120)=wordAt ans 3:=by simpa [addr,BitVec.add_assoc,w,t,wordAt] using e
 have back:t.pc=0x3a60#64:=by rw [show t.pc=(internalReq s).pc+4 from writeHash_pc _ _];rfl
 obtain ⟨reduce,rpc,whereOut,lo,mid,high,pres,mem⟩:=internal_projection t n back ((keep .x2 (by decide)).trans env.stack)
  ((keep .x23 (by decide)).trans const.factor) ans a b' c' e' ((before _ (spill_safe n)).trans out)
 obtain ⟨store,done,node,last,frameOut⟩:=internal_store (internalProj t) n rpc whereOut
  ((pres _ (by decide)).trans ((keep _ (by decide)).trans const.mask)) ans lo mid high
 refine ⟨21,33,internalOut (internalProj t),le_rfl,reduce.trans store,done,node,?_,?_,rfl⟩
 · exact fun i hi=>(last i hi).trans ((pres i hi).trans (keep i hi))
 · exact full_frame (fun q hq=>(mem q).trans (before q hq)) frameOut
#print axioms internal
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
end

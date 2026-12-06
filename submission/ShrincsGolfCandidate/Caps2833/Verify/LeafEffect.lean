import ShrincsGolfCandidate.Caps2833.Verify.HtOracle
import ShrincsGolfCandidate.Caps2833.Verify.CarryDigest
import ShrincsGolfCandidate.Caps2833.Verify.DigestGuardFrame
import ShrincsGolfCandidate.Caps2833.Verify.DigitStore
import ShrincsGolfCandidate.Caps2833.Verify.LeafSlot
import ShrincsGolfCandidate.Caps2833.Verify.Geometry
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterSlots
import ShrincsGolfCandidate.Caps2833.Verify.MergeResult
import ShrincsGolfCandidate.Caps2833.Verify.CarryTables
import ShrincsGolfCandidate.Caps2833.Verify.LayerProduct
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterFrame

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
private theorem epilogue_output (t : MachineState) (ss : t.getReg .x2=sp) (out : t.getReg .x6=result)
    (res : t.getReg .x7=22193#64) :
    ((finish t).getMem result,(finish t).getMem (result+8),(finish t).getMem (result+16))=
    (t.getMem sp,(t.getMem (sp+8) <<< 16) >>> 16,
       rv64_remu (rv64_remu (t.getMem (sp+24)) 36079#64 * 22193#64 + rv64_remu (t.getMem (sp+16)) 36079#64) 36079#64) := by
  simp [finish,b1d84,b1d54,b1d44,b1d14,b1d84Sym.res,b1d54Sym.res,b1d44Sym.res,b1d14Sym.res,
    Result.toState_getMem,Result.toState_getReg,E.eval,memEval,Addr.eval,BinOp.eval,RegFile.get,ss,out,res,sp,result,rv64_remu]
  <;> rfl


private theorem epilogue_frame (u : MachineState) (ss:u.getReg .x2=sp) (out:u.getReg .x6=result)
    (a : Word) (n0:a≠result) (n1:a≠result+8) (n2:a≠result+16) :
    (b1d44 (b1d14 u)).getMem a=u.getMem a := by
  simp [b1d44,b1d14,b1d44Sym.res,b1d14Sym.res,Result.toState_getMem,Result.toState_getReg,
    memEval,Addr.eval,E.eval,RegFile.get,ss,out,result] at n0 n1 n2 ⊢
  simp [n0,n1,n2]


theorem final_effect (entry s:MachineState) (a:BitVec 256) (stack:s.getReg .x2=sp)
    (out:s.getReg .x6=result) (res:s.getReg .x7=22193#64) (ra:s.getReg .x1=0x1848#64)
    (kept:Saved entry s) :
    let t:=completed s a
    t.pc=0x1848#64 ∧ t.getReg .x2=0xdffe70#64 ∧
    (t.getMem result,t.getMem (result+8),t.getMem (result+16))=PathMath.splitNode (project 112 a) ∧
    (∀ reg off,slot reg=some off→t.getReg reg=entry.getReg reg) ∧
    (∀q,Outside q→t.getMem q=s.getMem q):=by
  let p:=b1d00 s
  let u:=writeHash p a
  have ps:p.getReg .x2=sp:=stack
  have pd:p.getReg .x12=sp:=stack
  have us:u.getReg .x2=sp:=(writeHash_getReg _ _ _).trans stack
  have u6:u.getReg .x6=result:=(writeHash_getReg _ _ _).trans out
  have u7:u.getReg .x7=22193#64:=(writeHash_getReg _ _ _).trans res
  have u1:u.getReg .x1=0x1848#64:=(writeHash_getReg _ _ _).trans ra
  obtain ⟨stable,ret⟩:=return_abi u us
  rw [u1] at ret
  obtain ⟨w0,w1,w2,w3⟩:=writeHash_getMem_words p a
  rw [pd] at w0 w1 w2 w3
  have outsideHash (q:Word) (range:q.toNat<sp.toNat ∨ sp.toNat+32≤q.toNat):u.getMem q=s.getMem q:=by
    have neq (o:Word) (ho:o.toNat<32):q≠sp+o:=by
      intro ee;have eq:=congrArg BitVec.toNat ee
      change q.toNat<14679056 ∨14679056+32≤q.toNat at range
      rw [BitVec.toNat_add,show sp.toNat=14679056 from rfl,Nat.mod_eq_of_lt (by omega)] at eq
      omega
    exact writeHash_getMem_ne p a q (by rw [pd];exact neq 0#64 (by decide)) (by rw [pd];exact neq _ (by decide))
      (by rw [pd];exact neq _ (by decide)) (by rw [pd];exact neq _ (by decide))
  refine ⟨ret,stable,?_,?_,?_⟩
  · rw [epilogue_output u us u6 u7,show u.getMem sp=_ from w0,show u.getMem (sp+8)=_ from w1,
      show u.getMem (sp+16)=_ from w2,show u.getMem (sp+24)=_ from w3,BitVec.add_comm]
    rw [←PathMath.project]
    congr 2
    have clip (w:Word): (w<<<16)>>>16=w &&& 0xffffffffffff#64:=by
      apply BitVec.eq_of_toNat_eq
      have mask : (w &&& 0xffffffffffff#64).toNat=w.toNat%2^48 :=
        ShrincsGolfCandidate.F5_2871.Machine.CommonSub.bv_and_mask_toNat _ 48 (by decide)
      rw [mask,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
      omega
    exact clip _
  · apply restores entry u us u6
    intro reg off ho
    have size:512≤off ∧ off≤600:=by cases reg <;>simp [slot] at ho <;>omega
    have enough:(sp+BitVec.ofNat 64 off).toNat≥sp.toNat+32:=by
      rw [BitVec.toNat_add,show sp.toNat=14679056 from rfl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)];omega
    exact (outsideHash _ (.inr enough)).trans (kept reg off ho)
  · intro q hq
    have no (o:Word) (ho:o.toNat≤16):q≠result+o:=by
      intro e;have eq:=congrArg BitVec.toNat e
      rw [BitVec.toNat_add,show result.toNat=14679784 from rfl,Nat.mod_eq_of_lt (by omega)] at eq
      unfold Outside at hq
      change q.toNat<14679056 ∨ (14679056+608≤q.toNat ∧ (q.toNat<14679784 ∨14679784+24≤q.toNat)) at hq
      omega
    have e:=epilogue_frame u us u6 q (no 0#64 (by decide)) (no 8#64 (by decide)) (no 16#64 (by decide))
    apply e.trans
    exact outsideHash q (hq.elim Or.inl (fun g=>Or.inr (by have a:=g.1;omega)))
#print axioms final_effect
end ShrincsGolfCandidate.Caps2833.Verify.LeafHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafVectorRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833 LeafHash
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 650000

structure Start (entry s:MachineState) (p:Position) (l:Fin 4) (m:Wire.Material) (rank:Nat):Prop where
 pc:s.pc=0x1be4#64
 args:DigitVector.Fixed s (route p) l m (leafId p l) (treeId p l) rank
 zero:s.getReg .x30=0#64
 packed:LeafPrefix.State s [] (params (route p) l.val).len l (leafId p l) (treeId p l)
 returnAddr:s.getReg .x1=0x1848#64
 resultAddr:s.getReg .x6=result
 saved:Saved entry s

structure Result (entry start t:MachineState) (ans:Dig):Prop where
 pc:t.pc=0x1848#64
 stack:t.getReg .x2=0xdffe70#64
 node:(t.getMem result,t.getMem (result+8),t.getMem (result+16))=PathMath.splitNode (project 112 ans)
 saved:∀ reg off,slot reg=some off→t.getReg reg=entry.getReg reg
 mem:∀q,Outside q→t.getMem q=start.getMem q

def oracle (p:Position) (l:Fin 4) (m:Wire.Material) (rank:Nat):OracleComp HashSpec Dig:=do
  let nodes←HtOracle.ends (route p) l (treeId p l) (leafId p l) rank (layerNodes (route p) m l).chains
  HashSpec.query (leafQuery l.val (leafId p l) (treeId p l) nodes)

theorem run (entry s:MachineState) (p:Position) (l:Fin 4) (m:Wire.Material) (rank:Nat)
    (env:Start entry s p l m rank) (valid:Wire.Valid (route p) m)
    (fit:rank<(params (route p) l.val).words) :
    let z:=params (route p) l.val
    SimRun verifyImage s (oracle p l m rank) (53*z.len+26*(z.caps.sum-z.weight)+35)
       (fun t ans fee=>Result entry s t ans ∧ fee.cycles≤62*z.len+167*(z.caps.sum-z.weight)+826):=by
  let z:=params (route p) l.val
  have allDigits:=DigitVector.run s (route p) l m (leafId p l) (treeId p l) rank env.pc env.args env.zero env.packed valid fit
  have joined:=allDigits.bind (m₂:=35) (ideal₂:=fun nodes=>qQuery (leafQuery l.val (leafId p l) (treeId p l) nodes))
    (P₂:=fun _ _ _ t ans cost=>Result entry s t ans ∧ cost.cycles=826)
    (fun u xs paid got _=>by
      obtain ⟨pc,len,packed,regs,fr,_⟩:=got
      have st:u.getReg .x2=sp:=(regs _ (by decide)).trans env.args.work.stack
      have out:u.getReg .x6=result:=(regs _ (by decide)).trans env.resultAddr
      have factor:u.getReg .x7=22193#64:=(regs _ (by decide)).trans env.args.work.factor
      have link:u.getReg .x1=0x1848#64:=(regs _ (by decide)).trans env.returnAddr
      have save:=DigitStable.saved fr env.saved
      have message:=packed.finished len
      have call:=final_state u pc st out l.val (leafId p l) (treeId p l) xs (by have b:=packed.bounds;omega) message
      apply call.conseq le_rfl
      rintro t ans fee ⟨rfl,rfl⟩ _
      obtain ⟨whereAt,stack,obs,rd,wr⟩:=final_effect entry u ans st out factor link save
      refine ⟨⟨whereAt,stack,obs,rd,?_⟩,rfl⟩
      intro q hq
      apply (wr q hq).trans
      apply fr
      rcases hq with low|⟨high,_⟩
      · left;change q.toNat<14679056 at low;omega
      · right;change 14679056+608≤q.toNat at high;omega)
  apply joined.conseq le_rfl
  rintro t ans c ⟨_,_,a,b,done,_,⟨payload,last⟩,_,rfl⟩ _
  have bound:=done.2.2.2.2.2
  exact ⟨payload,by change a.cycles+b.cycles≤_;rw [last];omega⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.Verify.LeafVectorRun
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000

abbrev start (s:MachineState) (p:Position) (l:Fin 4):=LeafBegin.ready (LeafPrologue.lengthState s) (route p) l
def free (q:Word):Prop:=q.toNat<14679056 ∨ 14679664≤q.toNat

theorem leaf_small (p:Position) (l:Fin 4):leafId p l<2^20:=by
  obtain ⟨_,leaf,idx,_⟩:=Geometry.at_layer p l
  have bound:=pathIndex_lt p l
  have small:(params (route p) l.val).height≤10:=by cases e:route p <;>fin_cases l <;>decide +kernel
  have power:=Nat.pow_le_pow_right (by decide : 0<2) small
  rw [←idx] at bound
  split at leaf <;>omega

theorem entry (s:MachineState) (pc:s.pc=0x1a6c#64) (p:Position) (l:Fin 4) (m:Wire.Material) (rank:Nat)
    (env:LeafCall.Args s (route p) l (leafId p l) (treeId p l)) (ro:Initial.ReadOnly s)
    (material:Wire.RV.outputAt s (route p) m)
    (digitsAt:∀j:Fin 23,j.val<(params (route p) l.val).len→
        s.getByte (DigitInput.digitsBase+.ofNat 64 j.val)=.ofNat 8 (digits (params (route p) l.val) rank j.val)):
    ∃n c,n≤72 ∧ c≤81 ∧ Steps verifyImage s n c (start s p l) ∧ LeafVectorRun.Start s (start s p l) p l m rank ∧
      ∀q,free q→(start s p l).getMem q=s.getMem q:=by
  let a:=LeafPrologue.lengthState s
  let r:=route p
  let lf:=leafId p l
  let tree:=treeId p l
  let t:=start s p l
  have sm:=leaf_small p l
  obtain ⟨first,ap,shape,before,out,link,digit,nodes⟩:=LeafPrologue.stage s pc r l lf tree env ro sm
  obtain ⟨next,tp⟩:=LeafBegin.steps a ap r l shape
  obtain ⟨work,zero,offset,stride,cap,regs⟩:=LeafBegin.ready_regs a r l lf tree (by change leafId p l<2^32;omega) before
  have update:=LeafBegin.ready_memory a r l lf tree before
  have outside (q:Word) (hq:free q):t.getMem q=s.getMem q:=by
    have ne:q≠LeafHash.src:=by intro ee;subst q;revert hq;unfold free;decide
    exact (by rw [show t.getMem q=_ from update q,if_neg ne];exact LeafPrologue.outside s env.stack q hq)
  have readOnly:Initial.ReadOnly t:=ro.preserve (fun q hi=>outside q (.inr (by omega)))
  have mat:=MaterialFrame.material (s:=s) (t:=t) (fun q lo=>outside q (.inl (by omega))) r m material
  have bytes (j:Fin 23) (inside:j.val<(params r l.val).len):
      t.getByte (DigitInput.digitsBase+.ofNat 64 j.val)=.ofNat 8 (digits (params r l.val) rank j.val):=by
    apply Eq.trans _ (digitsAt j inside)
    unfold MachineState.getByte;rw [outside];right;have hi:=j.isLt
    rw [alignToDword_toNat,BitVec.toNat_add,show DigitInput.digitsBase.toNat=14679809 from rfl,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)];omega
  have saved:LeafHash.Saved s t:=by
    intro k off hk
    have bound:512≤off ∧ off≤600:=by cases k <;>simp [LeafHash.slot] at hk <;>omega
    have ne:LeafHash.sp+BitVec.ofNat 64 off≠LeafHash.src:=by
      intro ee;have e:=congrArg BitVec.toNat ee
      simp only [LeafHash.sp,LeafHash.src,BitVec.toNat_add,BitVec.toNat_ofNat] at e;omega
    rw [show t.getMem _=_ from update _,if_neg ne]
    exact LeafPrologue.saved s env.stack k off hk
  have init:=LeafBegin.initial_prefix a r l lf tree before (LeafPrologue.initialized s env.stack)
  refine ⟨_,_,?_,?_,first.trans next,⟨tp,⟨work,(regs _ (by decide)).trans digit,cap,(regs _ (by decide)).trans nodes,
      stride,offset,(regs _ (by decide)).trans shape.length,readOnly,mat,bytes⟩,zero,init,
      (regs _ (by decide)).trans link,(regs _ (by decide)).trans out,saved⟩,outside⟩
  all_goals split <;> decide
#print axioms entry
end ShrincsGolfCandidate.Caps2833.Verify.LeafEntry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem run (s:MachineState) (pc:s.pc=0x1a6c#64) (p:Position) (l:Fin 4) (m:Wire.Material) (rank:Nat)
    (env:LeafCall.Args s (route p) l (leafId p l) (treeId p l)) (ro:Initial.ReadOnly s)
    (mat:Wire.RV.outputAt s (route p) m) (ok:Wire.Valid (route p) m)
    (rankFits:rank<(params (route p) l.val).words)
    (digitsAt:∀j:Fin 23,j.val<(params (route p) l.val).len→
        s.getByte (DigitInput.digitsBase+.ofNat 64 j.val)=.ofNat 8 (digits (params (route p) l.val) rank j.val)):
    let z:=params (route p) l.val
    SimRun verifyImage s (LeafVectorRun.oracle p l m rank) (107+53*z.len+26*(z.caps.sum-z.weight))
      (fun t ans fee=>LeafVectorRun.Result s s t ans ∧ fee.cycles≤907+62*z.len+167*(z.caps.sum-z.weight)):=by
  obtain ⟨n,c,ns,cs,setup,args,frame⟩:=entry s pc p l m rank env ro mat digitsAt
  have core:=LeafVectorRun.run s (start s p l) p l m rank args ok rankFits
  apply (SimRun.steps_then setup core).conseq (by omega)
  rintro t result paid ⟨sub,⟨obs,price⟩,_,rfl⟩ _
  refine ⟨⟨obs.pc,obs.stack,obs.node,obs.saved,?_⟩,by change c+sub.cycles≤_;omega⟩
  intro q hq
  apply (obs.mem q hq).trans
  exact frame q (hq.elim Or.inl (fun g=>Or.inr g.1))
#print axioms run
end ShrincsGolfCandidate.Caps2833.Verify.LeafEntry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.PathMath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open MergeCall
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Inputs (s : MachineState) (l tree offset d lf child sister : Nat) : Prop where
  low : (s.getReg .x10,s.getReg .x11,s.getReg .x12)=splitNode child
  sibling : (s.getReg .x5,s.getReg .x7,s.getReg .x28)=splitNode sister
  leaf : s.getReg .x25=.ofNat 64 lf
  start : s.getReg .x6=.ofNat 64 offset
  counter : s.getReg .x13=.ofNat 64 d
  address : s.getReg .x17=.ofNat 64 (32+256*l)
  parent : s.getReg .x18=.ofNat 64 tree

theorem dispatch (s : MachineState) (ps:s.pc=0x1970#64)
    (l tree offset d lf child sister : Nat) (i:Inputs s l tree offset d lf child sister)
    (li:lf<2^31) (di:d<32) (off:offset+d<2^32) (ch:child<2^128) (si:sister<2^128) :
    let t:=b1970 s
    let j:=lf/2^d
    Steps verifyImage s 12 12 t ∧ t.pc=(if j%2=0 then 0x18b4#64 else 0x19a0#64) ∧
    (if j%2=0 then evenQuery t else oddQuery t)=
       (if j%2=0 then Logical.mergeQuery l (offset+d) (j/2) tree child sister else
          Logical.mergeQuery l (offset+d) (j/2) tree sister child) := by
  let j:=lf/2^d
  let t:=b1970 s
  have shift : (BinOp.w .srl).eval (s.getReg .x25) (s.getReg .x13)=BitVec.ofNat 64 j:=by
    rw [i.leaf,i.counter,srlw lf d li di]
  have next : (BinOp.w .srl).eval (.ofNat 64 j) 1#64=.ofNat 64 (j/2):=
    srlw j 1 (lt_of_le_of_lt (Nat.div_le_self _ _) li) (by decide)
  have th:t.getReg .x29=.ofNat 64 (32+256*l+4096*(offset+d)+65536*(j/2)):=by
    change (s.getReg .x17+(((s.getReg .x6+s.getReg .x13)<<<32)>>>20))+
      (((BinOp.w .srl).eval ((BinOp.w .srl).eval (s.getReg .x25) (s.getReg .x13)) 1#64)<<<16)=_
    rw [i.address,i.start,i.counter,i.leaf,srlw lf d li di,next,header l offset d (j/2) off]
  have win:t.pc=(if j%2=0 then 0x18b4#64 else 0x19a0#64):=by
    change (if (((BinOp.w .srl).eval (s.getReg .x25) (s.getReg .x13)) &&& 1#64)==0#64 then _ else _)=_
    rw [shift,parity];simp only [decide_eq_true_eq,E.eval]
  have rawL:(leftLo t,leftHi t)=(.ofNat 64 child,.ofNat 64 (child/2^64)):=by
    change (s.getReg .x10,(s.getReg .x12 <<< 48) ||| s.getReg .x11)=_
    have a:=congrArg Prod.fst i.low
    have b:=congrArg (fun x : Word×Word×Word=>x.2.1) i.low
    have c:=congrArg (fun x : Word×Word×Word=>x.2.2) i.low
    exact Prod.ext a (by rw [show s.getReg .x11=_ from b,show s.getReg .x12=_ from c,pack child ch])
  have rawR:(rightLo t,rightHi t)=(.ofNat 64 sister,.ofNat 64 (sister/2^64)):=by
    change (s.getReg .x5,(s.getReg .x28 <<< 48) ||| s.getReg .x7)=_
    have a:=congrArg Prod.fst i.sibling
    have b:=congrArg (fun x : Word×Word×Word=>x.2.1) i.sibling
    have c:=congrArg (fun x : Word×Word×Word=>x.2.2) i.sibling
    exact Prod.ext a (by rw [show s.getReg .x7=_ from b,show s.getReg .x28=_ from c,pack sister si])
  have tre:t.getReg .x18=.ofNat 64 tree:=i.parent
  refine ⟨b1970_steps s ps (by trivial),win,?_⟩
  change (if j%2=0 then evenQuery t else oddQuery t)=_
  by_cases e:j%2=0 <;>simp only [e,if_true,if_false,evenQuery,oddQuery,th,tre,
    show leftLo t=_ from congrArg Prod.fst rawL,show leftHi t=_ from congrArg Prod.snd rawL,
    show rightLo t=_ from congrArg Prod.fst rawR,show rightHi t=_ from congrArg Prod.snd rawR,
    logical]
  all_goals dsimp only [j] at e ⊢
  all_goals simp only [e,if_true,if_false]

#print axioms dispatch
end ShrincsGolfCandidate.Caps2833.Verify.PathMath
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.PathFetch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PathMath
set_option autoImplicit false
set_option maxHeartbeats 650000

structure Inputs (s:MachineState) (r:Bool) (l:Fin 4) (m:Wire.Material) (first:Nat) : Prop where
 stack:s.getReg .x2=MergeCall.sp
 base:s.getReg .x14=PathLoad.basePtr r l
 bias:s.getReg .x27=PathLoad.counterBias l
 table:s.getReg .x9=0x12000#64
 scale:s.getMem (MergeCall.sp+112#64)=0x1800000000#64
 special:(s.getReg .x19,s.getReg .x15,s.getReg .x16)=splitNode first
 readonly:Initial.ReadOnly s
 material:Wire.RV.outputAt s r m

def sibling (r:Bool) (l:Fin 4) (m:Wire.Material) (sister j:Nat):=
  if j=0 then sister else ((layerNodes r m l).outer[j-1]?).getD 0

def writes : List Reg := [.x5,.x7,.x28]
private theorem kept1934 (s:MachineState):RegsPreserved writes s (b1934 s):=by intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem kept1944 (s:MachineState):RegsPreserved writes s (b1944 s):=by intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem kept1948 (s:MachineState):RegsPreserved writes s (b1948 s):=by intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl

theorem fetch (s:MachineState) (pc:s.pc=0x1934#64) (r:Bool) (l:Fin 4) (m:Wire.Material)
    (first:Nat) (j:Fin 10) (env:Inputs s r l m first) (index:s.getReg .x13=.ofNat 64 j.val)
    (inside:j.val<(params r l.val).height) (small:first<2^128) (ok:Wire.Valid r m):
    ∃n c t,n≤15 ∧ c≤18 ∧ Steps verifyImage s n c t ∧ t.pc=0x1970#64 ∧
      (t.getReg .x5,t.getReg .x7,t.getReg .x28)=splitNode (sibling r l m first j.val) ∧ sibling r l m first j.val<2^128 ∧
      RegsPreserved writes s t ∧ PathFrame.Frame s t:=by
  by_cases z:j.val=0
  · have zero:s.getReg .x13=0#64:=by rw [index,z]
    obtain ⟨step,branch,seen⟩:=PathLoad.first s pc zero
    rw [sibling,if_pos z]
    exact ⟨4,4,b1934 s,by decide,by decide,step,branch,seen.trans env.special,small,kept1934 s,PathFrame.first _ env.stack⟩
  · obtain ⟨step,branch,seen⟩:=PathLoad.tail s pc r l j z env.readonly env.stack env.base index env.bias env.table env.scale
    obtain ⟨node,bound⟩:=MaterialView.outer_node s r m l (j.val-1) (by omega) env.material ok
    have ids:∀l:Fin 4,∀j:Fin 10,
        PathLoad.addr l j+8#64=BitVec.ofNat 64 (MaterialView.outerAddr l (j.val-1)+8) ∧
        PathLoad.addr l j+16#64=BitVec.ofNat 64 (MaterialView.outerAddr l (j.val-1)+16):=by decide +kernel
    rw [(ids l j).1,(ids l j).2] at seen
    rw [sibling,if_neg z]
    have mem:((PathLoad.later s).getReg .x5,(PathLoad.later s).getReg .x7,(PathLoad.later s).getReg .x28)=
        splitNode (((layerNodes r m l).outer[j.val-1]?).getD 0):=seen.trans node
    refine ⟨15,18,PathLoad.later s,le_rfl,le_rfl,step,branch,mem,lt_trans bound (by decide),?_,PathFrame.tail _ env.stack⟩
    exact fun k hk=>(kept1948 _ k hk).trans ((kept1944 _ k hk).trans (kept1934 s k hk))

#print axioms fetch
end ShrincsGolfCandidate.Caps2833.Verify.PathFetch
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.PathNode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PathMath MergeCall
set_option autoImplicit false
set_option maxHeartbeats 650000

structure Context (s:MachineState) : Prop where
 stack:s.getReg .x2=MergeCall.sp
 divisor:s.getReg .x26=36079#64
 factor:s.getReg .x21=22193#64
 mask:s.getReg .x20=0xffffffffffff#64

theorem dispatchContext (s:MachineState) (x:Context s) : Context (b1970 s) :=
  ⟨x.stack,x.divisor,x.factor,x.mask⟩

def query (l tree offset d lf child sister:Nat) : Query :=
  let j:=lf/2^d
  if j%2=0 then mergeQuery l (offset+d) (j/2) tree child sister else
    mergeQuery l (offset+d) (j/2) tree sister child

theorem run (s:MachineState) (pc:s.pc=0x1970#64)
    (l tree offset d lf child sister:Nat) (i:Inputs s l tree offset d lf child sister)
    (ctx:Context s) (li:lf<2^31) (di:d<32) (off:offset+d<2^32) (ch:child<2^128) (si:sister<2^128) :
    SimRun verifyImage s (qQuery (query l tree offset d lf child sister)) 45
      (fun t ans fee=>
        rawAt t ans ∧ (t.getReg .x10,t.getReg .x11,t.getReg .x12)=splitNode (Logical.project 112 ans) ∧
        fee.steps≤45 ∧ fee.cycles≤186 ∧ fee.blocks=1 ∧ fee.calls=1) :=by
  let u:=b1970 s
  obtain ⟨move,whereAt,hashEq⟩:=dispatch s pc l tree offset d lf child sister i li di off ch si
  have st:=dispatchContext s ctx
  let j:=lf/2^d
  change (if j%2=0 then evenQuery u else oddQuery u)=query l tree offset d lf child sister at hashEq
  change u.pc=(if j%2=0 then _ else _) at whereAt
  have post (t:MachineState) (ans:BitVec 256) (full:Projected t ans) :
      rawAt t ans ∧ (t.getReg .x10,t.getReg .x11,t.getReg .x12)=splitNode (Logical.project 112 ans) :=by
    obtain ⟨raw,a,b,c⟩:=full
    exact ⟨raw,by rw [a,b,c,PathMath.project]⟩
  by_cases e:j%2=0
  · rw [if_pos e] at whereAt hashEq
    rw [←hashEq]
    apply (SimRun.steps_then move (even_run u whereAt st.stack st.divisor st.factor st.mask)).conseq (by decide)
    rintro t ans fee ⟨_,⟨data,rfl⟩,_,rfl⟩ _
    exact ⟨(post t ans data).1,(post t ans data).2,by decide,by decide,rfl,rfl⟩
  · rw [if_neg e] at whereAt hashEq
    rw [←hashEq]
    apply (SimRun.steps_then move (odd_run u whereAt st.stack st.divisor st.factor st.mask)).conseq (by decide)
    rintro t ans fee ⟨_,⟨data,rfl⟩,_,rfl⟩ _
    exact ⟨(post t ans data).1,(post t ans data).2,by decide,by decide,rfl,rfl⟩

#print axioms run
end ShrincsGolfCandidate.Caps2833.Verify.PathNode
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.PathLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical PathNode
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PathMath MergeCall
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem body (s:MachineState) (pc:s.pc=0x1970#64)
    (l tree offset lf child sister:Nat) (j h:Fin 11) (i:Inputs s l tree offset j.val lf child sister)
    (height:s.getReg .x24=.ofNat 64 h.val)
    (ctx:Context s) (li:lf<2^31) (off:offset+j.val<2^32) (ch:child<2^128) (si:sister<2^128) :
    SimRun verifyImage s (qQuery (PathNode.query l tree offset j.val lf child sister)) 45
      (fun t ans fee=>
        rawAt t ans ∧ (t.getReg .x10,t.getReg .x11,t.getReg .x12)=splitNode (Logical.project 112 ans) ∧
        PathFrame.Frame s t ∧ t.getReg .x13=.ofNat 64 (j.val+1) ∧
        t.pc=(if h.val<j.val+2 then 0x156c#64 else 0x1934#64) ∧ fee.cycles≤186) :=by
  let d:=j.val
  have di:d<32:=by have b:=j.isLt;omega
  let u:=b1970 s
  obtain ⟨move,whereAt,hashEq⟩:=dispatch s pc l tree offset d lf child sister i li di off ch si
  have st:=dispatchContext s ctx
  let idx:=lf/2^d
  change (if idx%2=0 then evenQuery u else oddQuery u)=PathNode.query l tree offset d lf child sister at hashEq
  change u.pc=(if idx%2=0 then _ else _) at whereAt
  have post (t:MachineState) (ans:BitVec 256) (full:Projected t ans) :
      rawAt t ans ∧ (t.getReg .x10,t.getReg .x11,t.getReg .x12)=splitNode (Logical.project 112 ans) :=by
    obtain ⟨raw,a,b,c⟩:=full
    exact ⟨raw,by rw [a,b,c,PathMath.project]⟩
  by_cases e:idx%2=0
  · rw [if_pos e] at whereAt hashEq
    rw [←hashEq]
    apply (SimRun.steps_then move (even_exact u whereAt st.stack st.divisor st.factor st.mask)).conseq (by decide)
    rintro t ans fee ⟨_,⟨rfl,data,rfl⟩,_,rfl⟩ _
    have next:=PathFrame.even_iteration s ans j h i.counter height
    exact ⟨(post _ ans data).1,(post _ ans data).2,PathFrame.even s ans ctx.stack,next.1,next.2,by decide⟩
  · rw [if_neg e] at whereAt hashEq
    rw [←hashEq]
    apply (SimRun.steps_then move (odd_exact u whereAt st.stack st.divisor st.factor st.mask)).conseq (by decide)
    rintro t ans fee ⟨_,⟨rfl,data,rfl⟩,_,rfl⟩ _
    have next:=PathFrame.odd_iteration s ans j h i.counter height
    exact ⟨(post _ ans data).1,(post _ ans data).2,PathFrame.odd s ans ctx.stack,next.1,next.2,by decide⟩

#print axioms body
end ShrincsGolfCandidate.Caps2833.Verify.PathLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.PathStep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PathMath
set_option autoImplicit false
set_option maxHeartbeats 650000

structure Fixed (s:MachineState) (p:Position) (l:Fin 4) (m:Wire.Material) (first:Nat) : Prop where
 fetch:PathFetch.Inputs s (route p) l m first
 context:PathNode.Context s
 leaf:s.getReg .x25=.ofNat 64 (pathIndex p l)
 level:s.getReg .x6=.ofNat 64 (firstLevel p l+1)
 header:s.getReg .x17=.ofNat 64 (32+256*l.val)
 parent:s.getReg .x18=.ofNat 64 (treeId p l)
 height:s.getReg .x24=.ofNat 64 (params (route p) l.val).height

theorem Fixed.keep {s t:MachineState} {p:Position} {l:Fin 4} {m:Wire.Material} {first:Nat}
    (env:Fixed s p l m first) (keep:PathFrame.Frame s t):Fixed t p l m first:=by
  have reg (k:Reg) (h:k∉PathFrame.writes):t.getReg k=s.getReg k:=keep.regs k h
  have special:(t.getReg .x19,t.getReg .x15,t.getReg .x16)=splitNode first:=by
    rw [reg .x19 (by decide),reg .x15 (by decide),reg .x16 (by decide)];exact env.fetch.special
  refine ⟨⟨(reg _ (by decide)).trans env.fetch.stack,(reg _ (by decide)).trans env.fetch.base,
    (reg _ (by decide)).trans env.fetch.bias,(reg _ (by decide)).trans env.fetch.table,
    (keep.mem _ (Or.inl (by decide))).trans env.fetch.scale,special,?_,?_⟩,
    ⟨(reg _ (by decide)).trans env.context.stack,(reg _ (by decide)).trans env.context.divisor,
      (reg _ (by decide)).trans env.context.factor,(reg _ (by decide)).trans env.context.mask⟩,
    (reg _ (by decide)).trans env.leaf,(reg _ (by decide)).trans env.level,(reg _ (by decide)).trans env.header,
    (reg _ (by decide)).trans env.parent,(reg _ (by decide)).trans env.height⟩
  · exact env.fetch.readonly.preserve (fun a h=>keep.mem a (.inr (by change 14679664+296≤a.toNat;omega)))
  · exact MaterialFrame.material (fun a h=>keep.mem a (.inl (by change a.toNat<14679664+168;omega))) _ _ env.fetch.material

theorem run (s:MachineState) (p:Position) (l:Fin 4) (m:Wire.Material) (first:Nat) (j:Fin 10) (raw:Dig)
    (env:Fixed s p l m first) (pc:s.pc=0x1934#64) (ix:s.getReg .x13=.ofNat 64 j.val)
    (ch:(s.getReg .x10,s.getReg .x11,s.getReg .x12)=splitNode (project 112 raw))
    (inside:j.val<(params (route p) l.val).height) (small:first<2^128) (ok:Wire.Valid (route p) m):
    let sister:=PathFetch.sibling (route p) l m first j.val
    let qt:=PathNode.query l.val (treeId p l) (firstLevel p l+1) j.val (pathIndex p l) (project 112 raw) sister
    SimRun verifyImage s (qQuery qt) 60 (fun t ans fee=>
      MergeCall.rawAt t ans ∧ (t.getReg .x10,t.getReg .x11,t.getReg .x12)=splitNode (project 112 ans) ∧
      PathFrame.Frame s t ∧ t.getReg .x13=.ofNat 64 (j.val+1) ∧
      t.pc=(if (params (route p) l.val).height<j.val+2 then 0x156c#64 else 0x1934#64) ∧ fee.cycles≤204) :=by
  let r:=route p;let z:=params r l.val
  let sister:=PathFetch.sibling r l m first j.val
  have smallh:z.height≤10:=by cases e:r <;>fin_cases l <;>simp only [z,e] <;>decide +kernel
  let d:Fin 11:=⟨j.val,by have b:=j.isLt;omega⟩
  let h:Fin 11:=⟨z.height,by omega⟩
  obtain ⟨n,c,u,nlim,clim,hop,dest,seen,ss,regs,fr⟩:=PathFetch.fetch s pc r l m first j env.fetch ix inside small ok
  have ctx:PathNode.Context u:=(env.keep fr).context
  have args:Inputs u l.val (treeId p l) (firstLevel p l+1) d.val (pathIndex p l) (project 112 raw) sister:=by
    refine ⟨?_,seen,(env.keep fr).leaf,(env.keep fr).level,(regs _ (by decide)).trans ix,(env.keep fr).header,(env.keep fr).parent⟩
    rw [regs .x10 (by decide),regs .x11 (by decide),regs .x12 (by decide)];exact ch
  have leafSmall:pathIndex p l<2^31:=lt_of_lt_of_le (pathIndex_lt p l) (Nat.pow_le_pow_right (by decide) (by change z.height≤31;omega))
  have offset:firstLevel p l+1+d.val<2^32:=by
    have dlt:=j.isLt;unfold firstLevel;split <;>dsimp [d] <;>omega
  have child:project 112 raw<2^128:=lt_trans (project_lt 112 raw) (by decide)
  have body:=PathLoop.body u dest l.val (treeId p l) (firstLevel p l+1) (pathIndex p l)
    (project 112 raw) sister d h args (env.keep fr).height ctx leafSmall offset child ss
  apply (SimRun.steps_then hop body).conseq (by omega)
  rintro t ans fee ⟨paid,⟨obs,node,written,inc,whereAt,price⟩,_,rfl⟩ _
  exact ⟨obs,node,fr.trans written,inc,whereAt,by change c+paid.cycles≤204;omega⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.Verify.PathStep
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.PathBegin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PathMath WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev sp:Word:=MergeCall.sp
abbrev ready (s:MachineState):=b1888 (b1858 (b1848 s))
abbrev finishedFlag (l:Fin 4):Word:=BitVec.ofNat 64 l.val+0xfffffffffffffffd#64
structure Input (s:MachineState) (p:Position) (l:Fin 4) (m:Wire.Material) (sibling:Nat) (raw:Dig):Prop where
 stack:s.getReg .x2=sp
 height:s.getReg .x24=.ofNat 64 (params (route p) l.val).height
 leaf:s.getReg .x25=.ofNat 64 (pathIndex p l)
 parent:s.getReg .x18=.ofNat 64 (treeId p l)
 divisor:s.getReg .x26=36079#64
 factor:s.getReg .x21=22193#64
 mask:s.getReg .x20=0xffffffffffff#64
 sibling:pairNat (s.getReg .x19) (s.getReg .x9)=sibling
 node:(s.getMem (sp+120#64),s.getMem (sp+128#64),s.getMem (sp+136#64))=splitNode (project 112 raw)
 nextBias:s.getMem (sp+88#64)=PathLoad.counterBias l
 row:s.getMem (sp+56#64)=.ofNat 64 (256*l.val)
 atTop:s.getMem (sp+64#64)=finishedFlag l
 routeOffset:s.getMem (sp+104#64)=if route p then 16#64 else 0#64
 rowOffset:s.getMem (sp+96#64)=.ofNat 64 (4*l.val)
 scale:s.getMem (sp+112#64)=0x1800000000#64
 readonly:Initial.ReadOnly s
 material:Wire.RV.outputAt s (route p) m

theorem halves (lo hi:Word) :
    (lo,hi &&& 0xffffffffffff#64,hi >>> 48)=splitNode (pairNat lo hi):=by
  have a:=lo.isLt;have b:=hi.isLt
  have mask: (hi &&& 0xffffffffffff#64).toNat=hi.toNat %2^48:=
    ShrincsGolfCandidate.F5_2871.Machine.CommonSub.bv_and_mask_toNat _ 48 (by decide)
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq;simp only [splitNode,pairNat,BitVec.toNat_ofNat];omega
  · apply Prod.ext <;>apply BitVec.eq_of_toNat_eq
    · simp only [splitNode,pairNat,BitVec.toNat_ofNat,mask];omega
    · simp only [splitNode,pairNat,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat];omega

theorem index (r:Bool) (l:Fin 4):
  ((0xffc4d4#64+(if r then 16#64 else 0#64))+BitVec.ofNat 64 (4*l.val))=PathLoad.basePtr r l ∧
  (((if BitVec.ult 0#64 (finishedFlag l) then 1#64 else 0#64)+0xffffffffffffffff#64) &&&
   ((BinOp.w .sub).eval 9#64 (BitVec.ofNat 64 (params r l.val).height)))+1#64=
       BitVec.ofNat 64 ((if l.val=3 ∧ r then 1 else 0)+1) :=by
  cases r <;>fin_cases l <;>decide +kernel

theorem steps (s:MachineState) (pc:s.pc=0x1848#64) (stack:s.getReg .x2=sp) (height:s.getReg .x24≠0#64):
    Steps verifyImage s 27 27 (ready s) ∧ (ready s).pc=0x1934#64 ∧ ∀q,(ready s).getMem q=s.getMem q :=by
  let a:=b1848 s;let b:=b1858 a
  have ass:a.getReg .x2=sp:=stack
  have bss:b.getReg .x2=sp:=stack
  have first:=b1848_steps s pc (by simp only [Result.obligs,b1848Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack];decide)
  have ap:a.pc=0x1858#64:=by change (if s.getReg .x24==0#64 then _ else _)=_;simp [height,E.eval]
  have middle:=b1858_steps a ap (by simp only [Result.obligs,b1858Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ass];decide)
  have last:=b1888_steps b rfl (by simp only [Result.obligs,b1888Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,bss];decide)
  exact ⟨(first.trans middle).trans last,rfl,fun _=>rfl⟩
#print axioms steps
end ShrincsGolfCandidate.Caps2833.Verify.PathBegin
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 650000
abbrev sp:Word:=MergeCall.sp

def frame (l:Fin 4) (q:Word):Prop:=LayerState.retained q ∨ q=sp+88#64
def writes:List Reg:=[.x5,.x6,.x7,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x19,.x28,.x29]
structure Held (s:MachineState) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material):Prop extends LayerState.Static s p pk m where
 idx:s.getReg .x30=.ofNat 64 l.val
 table:s.getReg .x31=0x12000#64
 location:s.getReg .x23=.ofNat 64 (Geometry.word p l / 2^(params (route p) l.val).height)
 left:s.getReg .x1=.ofNat 64 (Geometry.rest p l-(params (route p) l.val).height)
 leaf:s.getReg .x27=.ofNat 64 (leafId p l)
 parent:s.getReg .x18=.ofNat 64 (treeId p l)
 path:s.getReg .x25=.ofNat 64 (pathIndex p l)
 height:s.getReg .x24=.ofNat 64 (params (route p) l.val).height
 minus:s.getReg .x22=0xffffffffffffffff#64
 bias:s.getMem (sp+88#64)=PathLoad.counterBias l

theorem Held.keep {s t:MachineState} {p:Position} {l:Fin 4} {pk:PublicKey} {m:Wire.Material}
    (env:Held s p l pk m) (regs:RegsPreserved writes s t)
    (mem:∀q,frame l q→t.getMem q=s.getMem q):Held t p l pk m:=by
  have K:LayerState.Regs s t:=by
    intro k hk;apply regs
    cases k <;>simp [writes] at *
  refine ⟨env.toStatic.keep K (fun a h=>mem a (.inl h)),(regs _ (by decide)).trans env.idx,
    (regs _ (by decide)).trans env.table,(regs _ (by decide)).trans env.location,(regs _ (by decide)).trans env.left,
    (regs _ (by decide)).trans env.leaf,(regs _ (by decide)).trans env.parent,(regs _ (by decide)).trans env.path,
    (regs _ (by decide)).trans env.height,(regs _ (by decide)).trans env.minus,(mem _ (.inr rfl)).trans env.bias⟩

theorem untouched_slots (l:Fin 4) (a:Word) (inside:frame l a):
    a≠sp+56#64 ∧ a≠sp+64#64 ∧ a≠sp+96#64:=by
  have test:∀i:Fin 9,LayerState.addr i≠sp+56#64 ∧ LayerState.addr i≠sp+64#64 ∧ LayerState.addr i≠sp+96#64:=by decide +kernel
  rcases inside with (lo|hi|⟨i,rfl⟩)|rfl
  · have nope (k:Word) (b:2^21≤(sp+k).toNat):a≠sp+k:=by intro ee;rw [ee] at lo;omega
    exact ⟨nope _ (by decide),nope _ (by decide),nope _ (by decide)⟩
  · have nope (k:Word) (b:(sp+k).toNat<16337216):a≠sp+k:=by intro ee;rw [ee] at hi;omega
    exact ⟨nope _ (by decide),nope _ (by decide),nope _ (by decide)⟩
  · exact test i
  · decide

structure Before (s:MachineState) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material):Prop extends Held s p l pk m where
 stride:s.getReg .x6=.ofNat 64 (4*l.val)
 flag:s.getReg .x16=PathBegin.finishedFlag l
 header:s.getReg .x17=.ofNat 64 (256*l.val)

structure Packed (s:MachineState) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material) (rank:Nat):Prop extends Held s p l pk m where
 layer:s.getReg .x10=.ofNat 64 (Parameters.layer (route p) l)
 value:pairNat (s.getReg .x11) (s.getReg .x12)=rank
 stride:s.getMem (sp+96#64)=.ofNat 64 (4*l.val)
 flag:s.getMem (sp+64#64)=PathBegin.finishedFlag l
 header:s.getMem (sp+56#64)=.ofNat 64 (256*l.val)

#print axioms Held.keep
#print axioms untouched_slots
end ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 650000

structure Ready (t:MachineState) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material) (rank sibling:Nat):Prop extends Packed t p l pk m rank where
 pc:t.pc=0x17d4#64
 pair:pairNat (t.getReg .x19) (t.getReg .x9)=sibling
 fits:rank<(params (route p) l.val).words
 small:sibling<MerkleSize

def picked (p:Position) (l:Fin 4) (m:Wire.Material) (digest:Nat):Option (Nat×Nat):=
  match readRank (params (route p) l.val) digest with
  | none=>none
  | some (carry,rank)=>
    let sibling:=(layerNodes (route p) m l).quotient*(params (route p) l.val).divisor+carry
    if sibling≥MerkleSize then none else some (rank,sibling)

private theorem guardKeeps (k:Reg) (h:k∉writes):DigestGuard.untouched k:=by
  cases k <;>simp [writes,DigestGuard.untouched] at *
private theorem scanKeeps (k:Reg) (h:k∉writes):k∉Carry.prepareWrites:=by
  cases k <;>simp [writes,Carry.prepareWrites] at *

theorem decideRank (s:MachineState) (pc:s.pc=0x1684#64) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material)
    (raw:Wire.Raw) (decoded:Wire.decode (route p) raw=some m) (value:Nat)
    (env:Before s p l pk m) (word:pairNat (s.getReg .x11) (s.getReg .x12)=value):
    ∃n c t,n≤483 ∧ c≤492 ∧ Steps verifyImage s n c t ∧
        (match picked p l m value with |none=>HtReturn.Fail t|some (rank,sibling)=>Ready t p l pk m rank sibling):=by
  let r:=route p;let z:=params r l.val
  have layout:DigestGuard.Layout s r l:=⟨env.stack,env.idx,env.slot 3,env.ro⟩
  obtain ⟨n,t,ns,test,mem,regs,whereAt⟩:=DigestGuard.classify s pc r l value layout word
  have keeps (k:Reg) (hk:k∉writes):t.getReg k=s.getReg k:=by
    exact regs k (guardKeeps k hk)
  have h:=env.toHeld.keep keeps (fun a _=>mem a)
  rcases whereAt with reject|ok
  · have shape:picked p l m value=none:=by
      have eq:readRank (params (route p) l.val) value=none:=reject.none
      simp only [picked,eq]
    exact ⟨n,n,t,by omega,by omega,test,by rw [shape];exact h.toStatic.abort reject.pc⟩
  · have context:Carry.TableInputs t r l:=⟨h.stack,h.slot 2,ok.index,h.slot 6,
       (regs _ (by unfold DigestGuard.untouched;decide)).trans env.stride,h.ro⟩
    obtain ⟨fuel,u,carry,rank,cost,scan,up,read,lo,fit,actual,rk,rad,regsU,memU⟩:=
      Carry.accepted_run t ok.pc r l context h.one h.minus ok.zero value ok.value ok.positive ok.upper
    have staticU:=h.keep (fun k no=>regsU k (scanKeeps k no))
      (fun a ha=>by obtain ⟨c1,c2,c3⟩:=untouched_slots l a ha;rw [memU,Carry.stores,if_neg c3,if_neg c2,if_neg c1])
    have prod:LayerProduct.Input u r m l carry:=⟨staticU.idx,staticU.table,rad,actual,staticU.stack,staticU.slot 1,staticU.material⟩
    let finish:=b17bc (b178c u)
    obtain ⟨tail,limbs,branch,memory⟩:=LayerProduct.run u up r m l raw decoded carry lo prod
    have finalRegs:RegsPreserved writes u finish:=by intro k hk;cases k <;>first|exact False.elim (hk (by decide))|rfl
    have final:=staticU.keep finalRegs (fun a _=>memory a)
    let target:=(layerNodes r m l).quotient*z.divisor+carry
    have readActual:readRank (params (route p) l.val) value=some (carry,rank):=read
    have dest:finish.pc=(if MerkleSize≤target then 0x1a2c#64 else 0x17d4#64):=branch
    refine ⟨n+fuel+18,n+fuel+27,finish,by omega,by omega,(test.trans scan).trans tail,?_⟩
    by_cases large:MerkleSize≤target
    · have failed:picked p l m value=none:=by
        unfold picked;rw [readActual];change (if MerkleSize≤target then none else some (rank,target))=none;rw [if_pos large]
      rw [failed];exact final.toStatic.abort (by simpa only [if_pos large] using dest)
    · have passed:picked p l m value=some (rank,target):=by
        unfold picked;rw [readActual];change (if MerkleSize≤target then none else some (rank,target))=_;rw [if_neg large]
      rw [passed]
      have slot6:finish.getMem (sp+96#64)=s.getReg .x6:=by
        rw [memory,memU,Carry.stores,if_pos rfl];exact regs _ (by unfold DigestGuard.untouched;decide)
      have slot16:finish.getMem (sp+64#64)=s.getReg .x16:=by
        rw [memory,memU,Carry.stores,if_neg (by decide),if_pos rfl];exact regs _ (by unfold DigestGuard.untouched;decide)
      have slot17:finish.getMem (sp+56#64)=s.getReg .x17:=by
        rw [memory,memU,Carry.stores,if_neg (by decide),if_neg (by decide),if_pos rfl];exact regs _ (by unfold DigestGuard.untouched;decide)
      refine ⟨⟨final,?_,rk,slot6.trans env.stride,slot16.trans env.flag,slot17.trans env.header⟩,
        by simpa only [if_neg large] using dest,limbs,fit,Nat.lt_of_not_ge large⟩
      exact (regsU _ (by decide)).trans ok.layer

#print axioms decideRank
end ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev loaded (s:MachineState):=b159c (b158c s)
abbrev shaped (s:MachineState):=b15a0 (loaded s)
abbrev digesting (s:MachineState):=b15d0 (shaped s)
structure Stage (s:MachineState) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material) (child:Dig):Prop extends Held s p l pk m where
 args:DigestCall.Args s l.val (leafId p l) (treeId p l) (layerNodes (route p) m l).counter child
 stride:s.getReg .x6=.ofNat 64 (4*l.val)
 flag:s.getReg .x16=PathBegin.finishedFlag l

private theorem retained88 (a:Word) (h:LayerState.retained a):a≠sp+88#64:=by
  rcases h with lo|hi|⟨i,rfl⟩
  · intro ee;rw [ee] at lo;contradiction
  · intro ee;rw [ee] at hi;contradiction
  · fin_cases i <;>decide +kernel

private theorem finalFlag (a:MachineState) (l:Fin 4) (row:a.getReg .x30=.ofNat 64 l.val):
  (b15a0 a).getReg .x10=(if l.val=3 then 1#64 else 0#64):=by
  simp only [b15a0,b15a0Sym.res,Result.toState_getReg,RegFile.get,E.eval,BinOp.eval,row]
  fin_cases l <;>rfl

theorem beginLayer (s:MachineState) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material) (child:Dig)
    (env:LayerState.At s p l pk m child):
    Steps verifyImage s 29 29 (digesting s) ∧ (digesting s).pc=0x1600#64 ∧ Stage (digesting s) p l pk m child:=by
  let r:=route p;let a:=loaded s;let b:=shaped s;let u:=digesting s
  obtain ⟨step,branch,height,ram⟩:=HeightLoad.load s env.pc env.stack r l env.index (env.slot 4) env.ro
  have shape:LayerShape.Input a p l:=⟨env.loc,env.left,height,env.minusOne,env.one,env.index⟩
  obtain ⟨shapeSteps,stable,path,parent,location,left⟩:=LayerShape.stage a branch p l shape
  have kept (q:Word) (hn:q≠sp+88#64): b.getMem q=s.getMem q:=by
    change a.getMem q=s.getMem q;rw [show a.getMem q=_ from ram q,if_neg hn]
  have snap:LayerState.Static b p pk m:=env.toStatic.keep (by intro k hk;cases k <;>simp at hk <;>rfl)
    (fun q h=>kept q (retained88 q h))
  have raw:MergeCall.rawAt b child:=by
    obtain ⟨n0,n1,n2,n3⟩:=env.childAt
    exact ⟨(kept _ (by decide)).trans n0,(kept _ (by decide)).trans n1,(kept _ (by decide)).trans n2,(kept _ (by decide)).trans n3⟩
  have choice:=finalFlag a l env.index
  have din:DigestEntry.Inputs b p l m child:=⟨snap.stack,env.index,env.table,path,choice,snap.slot 5,parent,
      snap.factor,snap.divisor,snap.mask,raw,snap.material⟩
  obtain ⟨unpack,target,args⟩:=DigestEntry.run b stable p l m child din
  have bias:u.getMem (sp+88#64)=PathLoad.counterBias l:=by change a.getMem (sp+88#64)=_;rw [show a.getMem _=_ from ram _,if_pos rfl,env.bias]
  have offs:u.getReg .x6=.ofNat 64 (4*l.val):=by change s.getReg .x30<<<2=_;rw [env.index];fin_cases l <;>rfl
  have fl:u.getReg .x16=PathBegin.finishedFlag l:=by change a.getReg .x30+0xfffffffffffffffd#64=_;rw [show a.getReg .x30=_ from env.index]
  have fixed:LayerState.Static u p pk m:=snap.keep (by intro k hk;cases k <;>simp at hk <;>rfl) (fun _ _=>rfl)
  exact ⟨(step.trans shapeSteps).trans unpack,target,⟨⟨fixed,env.index,env.table,location,left,args.leaf,parent,path,height,env.minusOne,bias⟩,
    args,offs,fl⟩⟩
#print axioms beginLayer
end ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem counter (r:Bool) (m:Wire.Material) (l:Fin 4) (ok:Wire.Valid r m):
    (layerNodes r m l).counter<2^32:=by
  have sum:=ok.2.2.2
  change m.counters (reverseFour l)<2^32
  cases r <;>fin_cases l <;>simp only [Wire.coarse,Wire.bucket,Wire.Simplex.sum4,reverseFour] at sum ⊢
  all_goals first|change m.counters 0<2^32;omega|change m.counters 1<2^32;omega|change m.counters 2<2^32;omega|change m.counters 3<2^32;omega

private theorem safe (l:Fin 4) (q:Word) (h:frame l q):DigestCall.free q:=by
  rcases h with (lo|hi|⟨i,rfl⟩)|rfl
  · exact .inl (by change q.toNat<14679664+200;omega)
  · exact .inr (by change 14679664+296≤q.toNat;omega)
  · fin_cases i <;>unfold DigestCall.free <;>decide +kernel
  · unfold DigestCall.free;decide

private theorem keepDigest (k:Reg) (h:k∉writes):k∉DigestCall.writes:=by
  cases k <;>simp [writes,DigestCall.writes] at *

theorem hash (s:MachineState) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material) (child:Dig)
    (env:Stage s p l pk m child) (pc:s.pc=0x1600#64) (valid:Wire.Valid (route p) m):
    SimRun verifyImage s (qQuery (digestQuery l.val (leafId p l) (treeId p l) (layerNodes (route p) m l).counter child)) 33
       (fun t ans fee=>t.pc=0x1684#64 ∧ Before t p l pk m ∧ pairNat (t.getReg .x11) (t.getReg .x12)=project 112 ans ∧ fee.cycles=174):=by
  have sm:=LeafEntry.leaf_small p l
  have main:=DigestCall.run s l.val (leafId p l) (treeId p l) (layerNodes (route p) m l).counter child env.args pc l.isLt
      (by omega) (counter _ _ _ valid)
  apply main.conseq le_rfl
  rintro t ans fee ⟨rfl,dest,words,rfl⟩ _
  let t:=DigestCall.result s ans
  have fr:=DigestCall.frame s ans env.stack
  have ctx:=env.toHeld.keep (fun k no=>fr.regs k (keepDigest k no)) (fun q h=>fr.mem q (safe l q h))
  have raw:pairNat (t.getReg .x11) (t.getReg .x12)=project 112 ans:=by
    obtain ⟨left,right⟩:=Prod.mk.inj words;rw [left,right,DigestGuard.digest_value]
  have pre:(DigestCall.pre s).getReg .x17=s.getReg .x30<<<8:=rfl
  have out:t.getReg .x17=(DigestCall.pre s).getReg .x17:=by
    have unchanged (a:MachineState):(b1654 a).getReg .x17=a.getReg .x17:=rfl
    exact (unchanged _).trans (writeHash_getReg _ _ _)
  have row:t.getReg .x17=.ofNat 64 (256*l.val):=by rw [out,pre,env.idx];fin_cases l <;>rfl
  exact ⟨dest,⟨ctx,(fr.regs _ (by decide)).trans env.stride,(fr.regs _ (by decide)).trans env.flag,row⟩,raw,rfl⟩
#print axioms hash
end ShrincsGolfCandidate.Caps2833.Verify.LayerCursor
end

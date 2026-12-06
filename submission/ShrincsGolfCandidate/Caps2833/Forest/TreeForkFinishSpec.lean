import ShrincsGolfCandidate.Caps2833.Forest.TreeIngress
import ShrincsGolfCandidate.Caps2833.Forest.TreeHashInternalReq
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.Forest.TreeGuardPrepare
import ShrincsGolfCandidate.Caps2833.Forest.TreeTableData

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Address
set_option autoImplicit false
noncomputable section

structure MergeOutput (n:Fin 5)(caller s t:MachineState)(pair:(Nat×Saved)×(Nat×Saved))(out:Nat×Saved)(c:ExecCost):Prop where
  pc : t.pc=returnPC n
  sp : t.getReg .x2=TreeFrame.entrySp n
  preserved : ∀j k,TreeFrame.slot j=some k → t.getReg j=caller.getReg j
  node : Inner.NodeMem t (dest n) out.1
  bound : out.1<2^113*36079
  saved : out.2=joined pair
  openings : SameOpen s t
  frame : MemEqOutside (writes n) s t
  cost : c=⟨64,205,1,1⟩

def MergeRun : Prop := ∀(d:Decoded)(r:Fin 12)(n:Fin 5)(owner h:Nat)(idx:Fin 16)(start p caller:MachineState)
  (pair:(Nat×Saved)×(Nat×Saved))(fee:ExecCost),PairOutput n d r owner h idx.val start p pair fee →
  TreeFrame.Saved n caller p → caller.getReg .x1=returnPC n → p.getMem 0x1b00d8#64=w (flat d.position) →
  SimRun signImage p (mergeIdeal d r owner h idx.val pair) 64 (MergeOutput n caller p · pair)
end
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Address
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

theorem merge_run : MergeRun :=by
  intro d r n owner h idx start p caller pair fee before spilled ra position
  have I:=TreeParent.pair_input idx before.controller before.left before.right position
  have F:=before.controller.fixed
  have const : TreeHash.Constants p:=⟨F.mask,F.coeff⟩
  have out:p.getMem (TreeHash.addr n 32)=TreeHash.w (TreeHash.dest n):=by
    rw [TreeParent.hashCell,dest_match];exact before.controller.locals.dest
  have H:=TreeHash.internal p n (flat d.position) (16+levelTag r owner h+idx.val*2^23) pair.1.1 pair.2.1 before.pc I const out
  have Q:=SimRun.map (fun x=>(project false x,joined pair)) H
  apply Q.then_steps_var (M:=15)
  rintro t _ c ⟨ans,⟨pc,node,kept,frame,rfl⟩,rfl⟩ _
  have ss:t.getReg .x2=TreeFrame.frameSp n:=(kept _ (by decide)).trans F.sp
  obtain ⟨E,R⟩:=TreeFrame.leave n caller t pc ss (hash_spills n false frame spilled)
  have whereRa:caller.getReg .x1=0x33e4#64 ∨ caller.getReg .x1=0x38dc#64:=by
    rw [ra];unfold returnPC;split <;>simp
  have M:=hash_frame n false frame
  have O:=hash_open n false frame
  have N:Inner.NodeMem t (dest n) (project false ans):=by rw [←dest_match];exact node
  refine ⟨15,15,TreeFrame.left t,le_rfl,E,⟨(TreeFrame.returnPc R whereRa).trans ra,R.sp,R.saved,?_,?_,rfl,?_,?_,?_⟩⟩
  · exact ⟨(R.mem _).trans N.1,(R.mem _).trans N.2.1,(R.mem _).trans N.2.2⟩
  · exact project_lt false ans
  · exact fun i k=>(R.mem _).trans (O i k)
  · exact fun a far=>(R.mem _).trans (M a far)
  · rfl
#print axioms merge_run
end
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure Prepared (n:Fin 5)(d:Decoded)(r:Fin 12)(owner h idx:Nat)(next guards:Array Nat)(s t:MachineState):Prop where
  pc : t.pc=0x38b8#64
  controller : TreeParent.Controller d r n owner (h+1) idx (dest n) false t
  input : TreeInputs.Input t d r next guards
  spills : TreeFrame.Saved n s t
  openings : SameOpen s t
  frame : MemEqOutside (writes n) s t

theorem forkStart (raw:BitVec 256)(d:Decoded)(hit:decode raw=some d)(r:Fin 12)(n:Fin 5)
    (owner h idx:Nat)(geo:n.val+(h+1)=rowDepth r)(ow:owner<nOwners d r)(ix:idx<2^(rowDepth r-(h+1)))
    (next guards:Array Nat)(s:MachineState)(mat:TreeInputs.Input s d r next guards)(args:Args n r owner (h+1) idx s):
    ∃t ns cs,Steps signImage s ns cs t ∧ ns≤100 ∧ cs≤111 ∧ ns≤cs ∧ Prepared n d r owner h idx next guards s t:=by
  have dep:(rowDepth r)≤4:=(show ∀j:Fin 12,rowDepth j≤4 by decide) r
  have J:=TreeLeafChild.indices r
  have small:idx<16:=by
    have :=Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le (rowDepth r) (h+1))
    omega
  let fq:Fin 5:=⟨h+1,by omega⟩
  let key:=TreeTable.ownerMatch d r owner
  let a:=arrival s key
  obtain ⟨step,I⟩:=ingress raw d hit r n owner fq idx ow next guards s mat args
  have leaf:= (decoded_limits raw d hit).2.1 r
  obtain ⟨stepP,pc,C,_⟩:=TreeParent.prepared fq ⟨idx,small⟩ I.ready (by dsimp only [fq];omega) (by dsimp only [fq];omega) (by omega)
  rw [I.dest] at C
  have M:=setup_outside n a I.ready.sp
  have total:OutsideFrame n s (TreeParent.setup a):=fun x b=>(M x b).trans (I.outside x b)
  refine ⟨TreeParent.setup a,_,_,step.trans stepP,?_,?_,?_,pc,C,mat.keep (fun x z=>total x (TreeInputs.static_outside n z)),
    setup_spills I.spills I.ready.sp,open_outside total,frame_outside total⟩
  all_goals cases TreeTable.ownerMatch d r owner <;> decide
#print axioms forkStart
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Address
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

theorem limits (j:Nat)(small:j≤4):stepsBound j≤200000 ∧ cyclesBound j≤500000:=
  (show ∀i:Fin 5,stepsBound i.val≤200000 ∧ cyclesBound i.val≤500000 by decide +kernel) ⟨j,by omega⟩

theorem fork {h:Nat}(side:SideRuns h)(merge:MergeRun):RunsAt (h+1):=by
  intro raw d hit r n geo owner idx ow ix next guards s mat args
  obtain ⟨start,ns,cs,setup,nsB,csB,low,S⟩:=forkStart raw d hit r n owner h idx geo ow ix next guards s mat args
  have P:=pairRun side raw d hit r n geo owner idx ow ix next guards start S.input S.pc S.controller
  have small:idx<16:=by
    have :=Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le (rowDepth r) (h+1))
    have J:=TreeLeafChild.indices r;omega
  let price:=2*(stepsBound h+1850)
  let result:=fun (p:MachineState) (x:(Nat×Saved)×(Nat×Saved)) (_:ExecCost) =>
    fun t out c=>MergeOutput n s p t x out c
  have finish:∀p pair c, PairOutput n d r owner h idx start p pair c → c.steps≤price →
      SimRun signImage p (mergeIdeal d r owner h idx pair) 64 (result p pair c):=by
    intro p pair fee B _
    have mem:TreeInputs.Pinned start p:=TreeInputs.static_frame n B.frame
    exact merge d r n owner h ⟨idx,small⟩ start p s pair fee B (TreeFrame.saved_of_mem S.spills B.spills) args.ra
      ((mem _ (by decide)).trans S.input.data.position)
  have joinedRun:=P.bind (ideal₂:=mergeIdeal d r owner h idx) (m₂:=64) (P₂:=result) finish
  rw [forkIdeal]
  apply (SimRun.steps_then setup joinedRun).conseq (by dsimp only [stepsBound];omega)
  rintro t out c ⟨cp,⟨p,pair,c1,c2,B,_,D,_,rfl⟩,_,rfl⟩ _
  have dep:(rowDepth r)≤4:=(show ∀j:Fin 12,rowDepth j≤4 by decide) r
  have cc:=D.cost
  subst c2
  have cyB:=B.cycles
  have sum:cs+(c1.cycles+205)≤cyclesBound (h+1):=by change _≤2*cyclesBound h+8000;omega
  refine ⟨⟨D.pc,D.sp,D.preserved,D.node,?_,?_,?_,S.frame.trans (B.frame.trans D.frame),
    sum.trans (limits (h+1) (by omega)).2,?_,?_,?_⟩,sum⟩
  · rw [D.saved]
    exact (B.captures.before S.openings).after D.openings
  · refine ⟨D.bound,?_⟩;rw [D.saved];exact B.bounded
  · rw [D.saved];exact B.counts
  · change 0+(c1.calls+1)=_
    rw [B.calls];change _=2*treeFee d.route r h+2*levelCap d r h+1;omega
  · change 0+(c1.blocks+1)=_
    rw [B.blocks];change _=2*treeFee d.route r h+2*levelCap d r h+1;omega
  · change ns+(c1.steps+64)≤cs+(c1.cycles+205)
    have b:=B.low;omega

theorem topOfLevels (run:∀h,RunsAt h):TopCall:=by
  intro raw d hit r owner ho next guards s mat pc sp ra dst row own ht ix
  have small:(rowDepth r)≤4:=(show ∀j:Fin 12,rowDepth j≤4 by decide) r
  have args:Args 0 r owner (rowDepth r) 0 s:=⟨pc,sp,ra,dst,row,own,ht,ix⟩
  have R:=run (rowDepth r) raw d hit r 0 (by simp) owner 0 ho (by simp) next guards s mat args
  exact R.conseq (limits _ small).1 (fun _ _ _ a _=>a.1)

theorem topOfParts (leaf:RunsAt 0)(side:∀h,RunsAt h → SideRuns h)(merge:MergeRun):TopCall:=by
  apply topOfLevels
  intro h;induction h with
  | zero=>exact leaf
  | succ h ih=>exact fork (side h ih) merge
#print axioms topOfParts
end
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
abbrev pos (d:Decoded):=F5Caps2833.Address.flat d.position
abbrev branchTag (r:Fin 12)(o i:Nat):=8+(256*r.val+4096*o)+i*2^20
abbrev child:=TreeLeafChild.childValue
abbrev heads (d:Decoded)(r:Fin 12)(o i:Nat)(xs:Saved):=
 ∀j,slotCount j xs=(if o=ownerAt d r ∧ i=d.leaves r >>> 0 then activeSlots (offset r) (rowDepth r) (guarded r) 0 j else 0)

structure AtHash (n:Fin 5)(d:Decoded)(r:Fin 12)(o i:Nat)(next:Array Nat)(s t:MachineState)(g:Nat×Saved):Prop where
 pc:t.pc=0x3c88#64
 args:TreeHash.LeafInput t n (pos d) (branchTag r o i) g.1 (child r next o i)
 const:TreeHash.Constants t
 out:t.getReg .x19=TreeHash.w (TreeHash.dest n)
 spills:TreeFrame.Saved n s t
 captures:Captures s t g.2
 bounds:∀p∈g.2,p.2<2^113*36079
 counts:heads d r o i g.2
 memory:MemEqOutside (writes n) s t

structure AtChild (n:Fin 5)(d:Decoded)(r:Fin 12)(o i:Nat)(next:Array Nat)(s t:MachineState):Prop where
 sp:t.getReg .x2=TreeFrame.frameSp n
 ptr:t.getReg .x22=0x1b00d8#64
 position:t.getMem 0x1b00d8#64=w (pos d)
 tag:t.getReg .x20=TreeTable.tag r o
 out:t.getReg .x19=TreeHash.w (TreeHash.dest n)
 const:TreeHash.Constants t
 val:TreeLeafChild.Observed t (child r next o i)
 spills:TreeFrame.Saved n s t
 outside:OutsideFrame n s t

theorem plain_heads (d:Decoded)(r:Fin 12)(o i:Nat)(off:guarded r=false):heads d r o i []:=by
 intro j;simp [activeSlots_zero,off]

theorem guard_heads (d:Decoded)(r:Fin 12)(o i cut:Nat)(on:guarded r=true):
 heads d r o i (TreeChain.saves (TreeGuardIngress.slot d r o i) cut):=by
 intro j
 by_cases h:o=ownerAt d r ∧ i=d.leaves r <;>
  simp [TreeGuardIngress.slot,h,TreeChain.saves,activeSlots_zero,on,slotCount,List.filter_cons] <;>split <;>rfl

theorem saves_bounded (slot:Option (Fin 49))(cut:Nat)(h:cut<2^113*36079):
 ∀p∈TreeChain.saves slot cut,p.2<2^113*36079:=by cases slot <;>simp [TreeChain.saves] <;>exact h

theorem digitsFit (raw:BitVec 256)(d:Decoded)(hit:decode raw=some d)(r:Fin 12)(on:guarded r=true):
 TreeGuardIngress.dig d r≤TreeGuardIngress.guardCap d.route r :=
 (decoded_digits raw d hit r).1 _ ((show ∀(b:Bool)(r:Fin 12),guarded r=true → rowDepth r.val<(rowCaps b r.val).length by decide +kernel) _ _ on)

theorem tag_word (r:Fin 12)(o i:Nat):w (i*2^20)+TreeTable.tag r o+8#64=w (branchTag r o i):=by
 change w (i*2^20)+w (4096*o+256*r.val)+w 8=w _
 repeat rw [←BitVec.ofNat_add]
 congr 1;unfold branchTag;omega

theorem childCommon {n:Fin 5}{d:Decoded}{r:Fin 12}{o i:Nat}{next gs:Array Nat}{s a t:MachineState}
 (A:Arrived n d r o 0 i next gs s a) (hit:TreeLeafChild.Observed t (child r next o i))
 (reg:RegsPreserved TreeLeafChild.plainRegs a t) (mem:∀q,t.getMem q=a.getMem q): AtChild n d r o i next s t:=
 ⟨(reg _ (by decide)).trans A.ready.sp,(reg _ (by decide)).trans A.ready.fs,(mem _).trans A.input.data.position,
  (reg _ (by decide)).trans A.ready.baseTag,(reg _ (by decide)).trans (A.ready.dest.trans (A.dest.trans (dest_match n).symm)),
  ⟨(reg _ (by decide)).trans A.ready.mask,(reg _ (by decide)).trans A.ready.coeff⟩,hit,
  TreeFrame.saved_of_mem A.spills (fun _ _ _=>mem _),fun q h=>(mem q).trans (A.outside q h)⟩

theorem chainSaved {n:Fin 5}{g:Bool}{s a b:MachineState}{cl:TreeChain.Clip}
 (prior:TreeFrame.Saved n s a)(masked:TreeChain.Masked g n a b cl):TreeFrame.Saved n s b:=by
 apply TreeFrame.saved_of_mem prior
 intro q k hk
 obtain ⟨j,rfl⟩:=slot_index hk
 let p:=TreeFrame.cell n (424-8*j.val)
 have far:farAt p (TreeChain.scratch n g)=true:=(show ∀(n:Fin 5)(g:Bool)(j:Fin 13),farAt (TreeFrame.cell n (424-8*j.val)) (TreeChain.scratch n g)=true by decide +kernel) n g j
 rw [masked p (fun v hv=>of_decide_eq_true (List.all_eq_true.mp far v hv))]
 cases cl with
 | none=>rfl
 | some v=>
   obtain ⟨z,x⟩:=v
   have h: p≠Inner.openAddr z.val+16#64 ∧ p≠Inner.openAddr z.val+8#64 ∧ p≠Inner.openAddr z.val:=
    (show ∀(n:Fin 5)(j:Fin 13)(z:Fin 49),let p:=TreeFrame.cell n (424-8*j.val); p≠Inner.openAddr z.val+16#64 ∧ p≠Inner.openAddr z.val+8#64 ∧ p≠Inner.openAddr z.val by decide +kernel) n j z
   simp only [TreeChain.put,if_neg h.1,if_neg h.2.1,if_neg h.2.2]
   rfl
#print axioms chainSaved
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall.Leaf
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
abbrev guardIdeal (d:Decoded)(r:Fin 12)(o i:Nat)(gs:Array Nat):OracleComp HashSpec (Nat×Saved):=
 if guarded r then TreeChain.ideal true (pos d) (TreeGuardIngress.tag r o i) (TreeGuardIngress.guardCap d.route r)
   (TreeGuardIngress.tap d r) (TreeGuardIngress.start r gs o i) (TreeGuardIngress.slot d r o i)
 else pure (0,[])
abbrev charge (d:Decoded)(r:Fin 12):=if guarded r then TreeGuardIngress.guardCap d.route r else 0
structure Charge (d:Decoded)(r:Fin 12)(c:ExecCost):Prop where
 cycles:c.cycles≤3000
 low:c.steps≤c.cycles
 calls:c.calls=charge d r
 blocks:c.blocks=charge d r

theorem plain {n:Fin 5}{d:Decoded}{r:Fin 12}{o i:Nat}{next gs:Array Nat}{s a:MachineState}
 (A:AtChild n d r o i next s a)(off:guarded r=false)(pc:a.pc=0x3c88#64)
 (hi:a.getReg .x7=0)(mid:a.getReg .x29=0)(lo:a.getReg .x28=0)(shift:a.getReg .x16=w (i*2^20)):
 SimRun signImage a (guardIdeal d r o i gs) 700 (fun t x c=>AtHash n d r o i next s t x ∧ Charge d r c):=by
 have hdr:TreeHash.LeafInput a n (pos d) (branchTag r o i) 0 (child r next o i):=
  ⟨A.sp.trans (frame_match n).symm,A.ptr,A.position,by rw [shift,A.tag,tag_word],lo,mid,hi,A.val.1,A.val.2.1,A.val.2.2⟩
 simp only [guardIdeal,off,Bool.false_eq_true,if_false]
 apply (SimRun.of_steps_val ((0,[]):Nat×Saved) (Steps.refl (image:=signImage) a)).conseq (by decide)
 rintro t x c ⟨rfl,rfl,rfl⟩ _
 exact ⟨⟨pc,hdr,A.const,A.out,A.spills,Captures.unchanged (open_outside A.outside),by simp,plain_heads _ _ _ _ off,
  frame_outside A.outside⟩,⟨by decide,by decide,by simp [charge,off,ExecCost.zero],by simp [charge,off,ExecCost.zero]⟩⟩

theorem guarded_part {n:Fin 5}{d:Decoded}{r:Fin 12}{o:Fin 256}{i:Fin 16}{next gs:Array Nat}{s a:MachineState}
 (A:AtChild n d r o i next s a)(env:TreeGuardIngress.Input a d r n o i)
 (rom:TreeInputs.Input a d r next gs)(owner:o.val<nOwners d r)(ix:i.val<2^rowDepth r)(on:guarded r=true)
 (fits:TreeGuardIngress.dig d r≤TreeGuardIngress.guardCap d.route r)(lf:d.leaves r<256):
 SimRun signImage a (guardIdeal d r o i gs) 700 (fun t x c=>AtHash n d r o i next s t x ∧ Charge d r c):=by
 obtain ⟨b,step,pc,cursor,sh,keep,mem⟩:=TreeGuardIngress.cursor a d r n o i gs next env rom owner ix on fits lf
 have cap:=TreeGuardIngress.cap_positive d.route r on
 have run:=TreeChain.run true n _ _ _ _ _ cap.2 (Nat.sub_le _ _) _ (rom.guardBound o owner i ix on) b cursor pc
 simp only [guardIdeal,on,if_true]
 apply (SimRun.steps_then step run).conseq (by omega)
 rintro t x c ⟨cost,⟨cut,small,vals,E⟩,_,rfl⟩ _
 have cand:TreeChain.valAt true t x.1:=E.env.value
 have tag:t.getReg .x20=TreeTable.tag r o:=(E.regs _ (by decide)).trans ((keep _ (by decide)).trans A.tag)
 have scaled:t.getReg .x16=w (i.val*2^20):=(E.regs _ (by decide)).trans sh
 have ob:TreeLeafChild.Observed t (child r next o i):=
   ⟨(E.regs _ (by decide)).trans ((keep _ (by decide)).trans A.val.1),
    (E.regs _ (by decide)).trans ((keep _ (by decide)).trans A.val.2.1),
    (E.regs _ (by decide)).trans ((keep _ (by decide)).trans A.val.2.2)⟩
 have hd:TreeHash.LeafInput t n (pos d) (branchTag r o i) x.1 (child r next o i):=
  ⟨(E.regs _ (by decide)).trans ((keep _ (by decide)).trans (A.sp.trans (frame_match n).symm)),E.env.ptr,E.env.loc,
   by rw [scaled,tag,tag_word],cand.1,cand.2.1,cand.2.2,ob.1,ob.2.1,ob.2.2⟩
 have inherited:OutsideFrame n s b:=fun q h=>(mem q).trans (A.outside q h)
 have saved:=chainSaved (TreeFrame.saved_of_mem A.spills (fun _ _ _=>mem _)) E.stored
 have cs:=captures_end E
 have cl:TreeHash.Constants t:=⟨E.env.mask,E.env.mul⟩
 refine ⟨⟨E.pc,hd,cl,(E.regs _ (by decide)).trans ((keep _ (by decide)).trans A.out),saved,
  vals.symm ▸ (cs.1.before (open_outside inherited)),
  vals.symm ▸ (saves_bounded _ cut small),vals.symm ▸ (guard_heads _ _ _ _ _ on),
  fun q h=>(cs.2 q h).trans (frame_outside inherited q h)⟩,?_⟩
 have pr:=E.price;have low:=E.low
 exact ⟨by change 45+cost.cycles≤3000;omega,by change 42+cost.steps≤45+cost.cycles;omega,
  by simpa [charge,on,ExecCost.add] using E.calls,by simpa [charge,on,ExecCost.add] using E.blocks⟩
#print axioms plain
#print axioms guarded_part
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall.Leaf
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
abbrev issue (d:Decoded)(r:Fin 12)(o i:Nat)(next:Array Nat)(g:Nat×Saved):OracleComp HashSpec (Nat×Saved):=
 (fun (ans:BitVec 256)=>(project false ans,g.2)) <$> qQuery (nodeQuery (pos d) (branchTag r o i) g.1 (child r next o i) false)
structure Returned (n:Fin 5)(d:Decoded)(r:Fin 12)(o i:Nat)(s t:MachineState)(x:Nat×Saved)(c:ExecCost):Prop where
 pc:t.pc=returnPC n
 sp:t.getReg .x2=TreeFrame.entrySp n
 kept:∀q k,TreeFrame.slot q=some k → t.getReg q=s.getReg q
 node:Inner.NodeMem t (dest n) x.1
 opened:Captures s t x.2
 bound:x.1<2^113*36079 ∧ ∀p∈x.2,p.2<2^113*36079
 counts:heads d r o i x.2
 frame:MemEqOutside (writes n) s t
 cost:c=⟨50,61+ORACLE_QUERY_RISCV_CYCLES,1,1⟩

theorem finish {n:Fin 5}{d:Decoded}{r:Fin 12}{o i:Nat}{next:Array Nat}{s a:MachineState}{g:Nat×Saved}
 (A:AtHash n d r o i next s a g)(ra:s.getReg .x1=returnPC n):
 SimRun signImage a (issue d r o i next g) 50 (Returned n d r o i s):=by
 have hash:=TreeHash.leaf a n _ _ _ _ A.pc A.args A.const A.out
 apply (SimRun.map (fun x:BitVec 256=>(project false x,g.2)) hash).then_steps_var (M:=15)
 rintro t x fee ⟨ans,⟨pc,node,regs,write,rfl⟩,rfl⟩ _
 obtain ⟨steps,back⟩:=TreeFrame.leave n s t pc
   ((regs _ (by decide)).trans (A.args.stack.trans (frame_match n))) (hash_spills n true write A.spills)
 rw [dest_match] at node
 have ret: (TreeFrame.left t).pc=returnPC n:=by
  rw [back.pc,ra];exact (show ∀j:Fin 5,returnPC j &&& 0xfffffffffffffffe#64=returnPC j by decide) n
 have box:Inner.NodeMem (TreeFrame.left t) (dest n) (project false ans):=
  ⟨(back.mem _).trans node.1,(back.mem _).trans node.2.1,(back.mem _).trans node.2.2⟩
 refine ⟨15,15,_,le_rfl,steps,ret,back.sp,back.saved,box,?_,⟨project_lt false ans,A.bounds⟩,A.counts,?_,rfl⟩
 · exact (A.captures.after (hash_open n true write)).after (fun j k=>back.mem _)
 · exact fun q h=>(back.mem q).trans ((hash_frame n true write q h).trans (A.memory q h))
#print axioms finish
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall.Leaf
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
structure StartCharge (d:Decoded)(r:Fin 12)(c:ExecCost):Prop where
 cycles:c.cycles≤3120
 low:c.steps≤c.cycles+85
 calls:c.calls=charge d r
 blocks:c.blocks=charge d r

theorem start {raw:BitVec 256}{d:Decoded}(hit:decode raw=some d)(r:Fin 12)(n:Fin 5)
 (o i:Nat)(owns:o<nOwners d r)(ix:i<2^rowDepth r)(next gs:Array Nat)(s:MachineState)
 (material:TreeInputs.Input s d r next gs)(args:Args n r o 0 i s):
 SimRun signImage s (guardIdeal d r o i gs) 900 (fun t x c=>AtHash n d r o i next s t x ∧ StartCharge d r c):=by
 obtain ⟨enter,A⟩:=ingress raw d hit r n o 0 i owns next gs s material args
 let a:=arrival s (TreeTable.ownerMatch d r o)
 have hcell:a.getReg .x2+88#64=TreeFrame.cell n 88:=by rw [A.ready.sp]
 obtain ⟨b,sz,fee,steps,sb,cb,v,mem,branch⟩:=TreeLeafChild.run A.input o i owns ix
  (by simpa only [Fin.val_zero,Nat.zero_eq,if_true] using A.ready.pc) A.ready.row A.ready.ix (hcell ▸ A.ready.save)
  (hcell ▸ (show ∀j:Fin 5,accessValid (TreeFrame.cell j 88) 8=true by decide +kernel) n)
 have body:SimRun signImage b (guardIdeal d r o i gs) 700 (fun t x c=>AtHash n d r o i next s t x ∧ Charge d r c):=by
  cases on:guarded r with
  | false=>
    simp only [on,Bool.false_eq_true,if_false] at branch
    obtain ⟨p,regs,hi,mid,lo,shift⟩:=branch
    exact plain (childCommon A v regs mem) on p hi mid lo shift
  | true=>
    simp only [on,if_true] at branch
    obtain ⟨p,regs⟩:=branch
    have common:=childCommon A v (regs.mono (by intro j hj;cases j <;>simp_all [TreeLeafChild.looseRegs,TreeLeafChild.plainRegs])) mem
    let ow:Fin 256:=⟨o,owns.trans_le (TreeLeafChild.owners d r)⟩
    let ind:Fin 16:=⟨i,ix.trans_le (TreeLeafChild.indices r)⟩
    have env:TreeGuardIngress.Input b d r n ow ind:=
      ⟨p,common.sp,(mem _).trans A.ready.save,(regs _ (by decide)).trans A.ready.depth,
       (regs _ (by decide)).trans A.ready.shortRow,(regs _ (by decide)).trans A.ready.ix,
       (regs _ (by decide)).trans A.ready.caps,(regs _ (by decide)).trans A.ready.digits,
       (regs _ (by decide)).trans A.ready.leaf,(regs _ (by decide)).trans A.ready.rowTag,
       (regs _ (by decide)).trans A.ready.ownerTag,(regs _ (by decide)).trans A.ready.slot,common.ptr,common.const.mask,common.const.factor⟩
    have leafLimit: d.leaves r<256:=((decoded_limits raw d hit).2.1 r).trans_le ((TreeLeafChild.indices r).trans (by decide))
    exact guarded_part common env (A.input.keep (fun q _=>mem q)) owns ix on (digitsFit raw d hit r on) leafLimit
 have costS:TreeTable.steps (TreeTable.ownerMatch d r o)≤44:=by unfold TreeTable.steps;split <;>decide
 have costC:TreeTable.cycles (TreeTable.ownerMatch d r o)≤50:=by unfold TreeTable.cycles;split <;>decide
 apply (SimRun.steps_then (enter.trans steps) body).conseq (by omega)
 rintro t x c ⟨sub,⟨post,pr⟩,_,rfl⟩ _
 refine ⟨post,?_,?_,by simpa [ExecCost.add] using pr.calls,by simpa [ExecCost.add] using pr.blocks⟩
 · have Z:=pr.cycles;change 14+TreeTable.cycles _+fee+sub.cycles≤3120;omega
 · have Z:=pr.low;change 14+TreeTable.steps _+sz+sub.steps≤14+TreeTable.cycles _+fee+sub.cycles+85;omega
#print axioms start
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall.Leaf
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Leaf
theorem ideal_eq (d:Decoded)(r:Fin 12)(o i:Nat)(next gs:Array Nat):
 treeM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) d r o next gs 0 i=
 guardIdeal d r o i gs >>= issue d r o i next:=by
 have tagged:4+(256*r.val+4096*o)+i*2^20=TreeGuardIngress.tag r o i:=by unfold TreeGuardIngress.tag;omega
 have choice:(TreeGuardIngress.slot d r o i).map (fun n=>(n.val,TreeGuardIngress.tap d r))=
     (if o=ownerAt d r ∧ i=d.leaves r then some (offset r,TreeGuardIngress.tap d r) else none):=by
   by_cases e:o=ownerAt d r ∧ i=d.leaves r <;>simp [TreeGuardIngress.slot,e]
 have bindIssue: issue d r o i next = fun (g:Nat×Saved)=>qQuery (nodeQuery (pos d) (branchTag r o i) g.1 (child r next o i) false) >>= fun ans=>pure (project false ans,g.2):=by
   funext g;simp only [issue,map_eq_bind_pure_comp,Function.comp_def]
 rw [bindIssue]
 cases v:guarded r <;>simp only [treeM,v,Bool.false_eq_true,if_false,if_true,guardIdeal,TreeChain.ideal,tagged,choice] <;>rfl
end Leaf

theorem leaf_run : RunsAt 0:=by
 intro raw d hit r n depth o i owns ix next gs s material args
 have start:=Leaf.start hit r n o i owns (by simpa using ix) next gs s material args
 rw [Leaf.ideal_eq]
 apply (start.bind (ideal₂:=Leaf.issue d r o i next)
   (P₂:=fun _ _ _ t x c=>Leaf.Returned n d r o i s t x c) (m₂:=50)
   (fun _ _ _ h _=>Leaf.finish h.1 args.ra)).conseq (by decide)
 rintro t x c ⟨mid,g,c1,c2,⟨_,price⟩,_,pr,_,rfl⟩ _
 have lim:=price.cycles;have low:=price.low
 rw [pr.cost]
 have cyc:(c1.add ⟨50,61+ORACLE_QUERY_RISCV_CYCLES,1,1⟩).cycles≤4000:=by
   change c1.cycles+191≤4000;omega
 have fee:treeFee d.route r 0=1+Leaf.charge d r:=rfl
 refine ⟨⟨pr.pc,pr.sp,pr.kept,pr.node,pr.opened,pr.bound,pr.counts,pr.frame,cyc.trans (by decide),?_,?_,?_⟩,cyc⟩
 · change c1.calls+1=_
   rw [price.calls,fee,Nat.add_comm]
 · change c1.blocks+1=_
   rw [price.blocks,fee,Nat.add_comm]
 · change c1.steps+50≤c1.cycles+191;omega
#print axioms leaf_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev leftWord (n:Fin 5)(k:Fin 3):=TreeFrame.childBank n false+w (8*k.val)
abbrev chainZones (n:Fin 5):=TreeChain.scratch n false++[(0x190000,0x190498)]
abbrev bankZones (n:Fin 5)(second:Bool):List (Nat×Nat):=
 [((TreeFrame.childBank n second).toNat,(TreeFrame.childBank n second).toNat+24)]
structure SideKeeps (n:Fin 5)(second:Bool)(s t:MachineState):Prop where
 frame:MemEqOutside (writes n) s t
 left:second=true→∀k:Fin 3,t.getMem (leftWord n k)=s.getMem (leftWord n k)
 spills:∀q k,TreeFrame.slot q=some k→t.getMem (TreeFrame.cell n k)=s.getMem (TreeFrame.cell n k)

theorem SideKeeps.unchanged {n:Fin 5}{side:Bool}{s t:MachineState}(keep:∀a,t.getMem a=s.getMem a):
    SideKeeps n side s t:=⟨fun a _=>keep a,fun _ _=>keep _,fun _ _ _=>keep _⟩
theorem SideKeeps.trans {n:Fin 5}{side:Bool}{s u t:MachineState}(a:SideKeeps n side s u)(b:SideKeeps n side u t):
    SideKeeps n side s t:=⟨a.frame.trans b.frame,fun h k=>(b.left h k).trans (a.left h k),
    fun q k h=>(b.spills q k h).trans (a.spills q k h)⟩

private abbrev apart (q:Word)(zones:List (Nat×Nat)):=zones.all (fun v=>decide (q.toNat<v.1 ∨ v.2≤q.toNat))
private abbrev covers (zones big:List (Nat×Nat)):=zones.all (fun z=>big.any (fun v=>decide (v.1≤z.1 ∧ z.2≤v.2)))
private theorem apply_frame {small big:List (Nat×Nat)} {s t:MachineState}(h:MemEqOutside small s t)
    (test:covers small big=true):MemEqOutside big s t:=by
 intro q hq;apply h;intro z hz
 have any:=List.all_eq_true.mp test z hz
 obtain ⟨v,hv,sub⟩:=List.any_eq_true.mp any
 simp only [decide_eq_true_eq] at sub
 rcases hq v hv with f|f <;>omega
private theorem preserve {z:List (Nat×Nat)}{s t:MachineState}(f:MemEqOutside z s t)(q:Word)(c:apart q z=true):
    t.getMem q=s.getMem q:=f q (fun v hv=>of_decide_eq_true (List.all_eq_true.mp c v hv))

private abbrev protectedSlots:List Nat:=[424,416,408,400,392,384,376,368,360,352,344,336,328]
private theorem spill_mem(q:Reg)(k:Nat)(h:TreeFrame.slot q=some k):k∈protectedSlots:=by
  cases q <;>simp only [TreeFrame.slot,Option.some.injEq,reduceCtorEq] at h <;>subst k <;>decide
private theorem side_from {n:Fin 5}{z:List (Nat×Nat)}{s t:MachineState}{side:Bool}
 (frame:MemEqOutside z s t)(inTree:covers z (writes n)=true)
 (bank:side=true→∀k:Fin 3,apart (leftWord n k) z=true)
 (spills:protectedSlots.all (fun k=>apart (TreeFrame.cell n k) z)=true):SideKeeps n side s t:=
 ⟨apply_frame frame inTree,fun e k=>preserve frame _ (bank e k),
   fun q k e=>preserve frame _ (List.all_eq_true.mp spills k (spill_mem q k e))⟩

theorem child_keeps (n:Fin 4){second:Bool}{s t:MachineState}(f:MemEqOutside (writes n.succ) s t):
    SideKeeps (TreeParent.current n) second s t:=by
  apply side_from f
  · exact (by decide +kernel : ∀j:Fin 4,covers (writes j.succ) (writes (TreeParent.current j))=true) n
  · intro _ k;exact (by decide +kernel : ∀(j:Fin 4)(b:Fin 3),apart (leftWord (TreeParent.current j) b) (writes j.succ)=true) n k
  · exact (by decide +kernel : ∀j:Fin 4,protectedSlots.all (fun k=>apart (TreeFrame.cell (TreeParent.current j) k) (writes j.succ))=true) n

theorem chain_frame {n:Fin 5}{clip:TreeChain.Clip}{s t:MachineState}
 (mask:TreeChain.Masked false n s t clip):MemEqOutside (chainZones n) s t:=by
  intro q hq
  rw [mask q (fun v hv=>hq v (List.mem_append_left _ hv))]
  cases clip with
  | none=>rfl
  | some z=>
    obtain ⟨i,x⟩:=z
    have band:=hq (0x190000,0x190498) (by simp [chainZones])
    have test:∀(j:Fin 49)(k:Fin 3),0x190000≤(cell j k).toNat ∧ (cell j k).toNat<0x190498:=by decide +kernel
    have skip(k:Fin 3):q≠cell i k:=by rintro rfl;have:=test i k;change _<0x190000 ∨ 0x190498≤_ at band;omega
    have zero:cell i 0=Inner.openAddr i.val:=by simp [cell,w]
    change (if q=cell i 2 then _ else if q=cell i 1 then _ else if q=Inner.openAddr i.val then _ else _)=_
    rw [←zero,if_neg (skip 2),if_neg (skip 1),if_neg (skip 0)]

theorem chain_keeps {n:Fin 5}{side:Bool}{s t:MachineState}(f:MemEqOutside (chainZones n) s t):SideKeeps n side s t:=by
  apply side_from f
  · exact (by decide +kernel : ∀n:Fin 5,covers (chainZones n) (writes n)=true) n
  · intro _ k;exact (by decide +kernel : ∀(n:Fin 5)(k:Fin 3),apart (leftWord n k) (chainZones n)=true) n k
  · exact (by decide +kernel : ∀n:Fin 5,protectedSlots.all (fun k=>apart (TreeFrame.cell n k) (chainZones n))=true) n

theorem bank_frame {n:Fin 5}{side:Bool}{s t:MachineState}
 (f:∀a,a≠TreeFrame.childBank n side→a≠TreeFrame.childBank n side+8#64→a≠TreeFrame.childBank n side+16#64→t.getMem a=s.getMem a):
    MemEqOutside (bankZones n side) s t:=by
  intro q hx
  have K:=hx _ (by simp [bankZones] : ((TreeFrame.childBank n side).toNat,(TreeFrame.childBank n side).toNat+24)∈bankZones n side)
  apply f <;>rintro rfl <;>revert K <;>clear hx f <;>revert side n <;>decide +kernel

theorem bank_keeps {n:Fin 5}{side:Bool}{s t:MachineState}(f:MemEqOutside (bankZones n side) s t):SideKeeps n side s t:=by
  apply side_from f
  · exact (by decide +kernel : ∀(n:Fin 5)(b:Bool),covers (bankZones n b) (writes n)=true) n side
  · rintro rfl k;exact (by decide +kernel : ∀(n:Fin 5)(k:Fin 3),apart (leftWord n k) (bankZones n true)=true) n k
  · exact (by decide +kernel : ∀(n:Fin 5)(b:Bool),protectedSlots.all (fun k=>apart (TreeFrame.cell n k) (bankZones n b))=true) n side

theorem bank_open_unchanged {n:Fin 5}{side:Bool}{s t:MachineState}(f:MemEqOutside (bankZones n side) s t):SameOpen s t:=
 fun i k=>preserve f _ ((by decide +kernel : ∀(n:Fin 5)(s:Bool)(i:Fin 49)(k:Fin 3),apart (cell i k) (bankZones n s)=true) n side i k)
theorem chain_locals {n:Fin 5}{s t:MachineState}(f:MemEqOutside (chainZones n) s t)(i:Fin 11):
    t.getMem (TreeFrame.cell n (8+8*i.val))=s.getMem (TreeFrame.cell n (8+8*i.val)):=
 preserve f _ ((by decide +kernel : ∀(n:Fin 5)(i:Fin 11),apart (TreeFrame.cell n (8+8*i.val)) (chainZones n)=true) n i)

theorem child_return {d:Decoded}{r:Fin 12}(n:Fin 4){owner h idx:Nat}{out:Word}{side:Bool}{s t:MachineState}{v:Nat×Saved}{bill:ExecCost}
 (C:TreeParent.Child d r (TreeParent.current n) owner (h+1) idx out side s)
 (post:Output n.succ d r owner h (TreeParent.childIx idx side) s t v bill):
 TreeParent.Returned d r (TreeParent.current n) owner (h+1) idx out side t:=by
  apply TreeParent.resume n C (pre:=t)
  · exact ⟨by rw [post.pc,C.ra];rfl,post.sp,post.preserved,fun _ _ _=>rfl,fun _=>rfl⟩
  · intro i
    exact preserve post.frame _ ((by decide +kernel : ∀(n:Fin 4)(i:Fin 11),apart (TreeFrame.cell (TreeParent.current n) (8+8*i.val)) (writes n.succ)=true) n i)

#print axioms child_return
#print axioms chain_keeps
#print axioms bank_keeps
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Address
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev sideSlot (d:Decoded)(r:Fin 12)(o h idx:Nat)(side:Bool):=TreeParent.branchSlot d r o (h+1) idx side
abbrev sideTag (r:Fin 12)(o h idx:Nat)(side:Bool):=TreeParent.edgeTag r o (h+1) (TreeParent.childIx idx side)
abbrev tap (d:Decoded)(r:Fin 12)(h:Nat):=TreeParent.tap d r (h+1)
abbrev markCount (d:Decoded)(r:Fin 12)(o h idx:Nat)(side:Bool)(i:Nat):=
 if wantSlot d r o h (TreeParent.childIx idx side) then (if openSlot r h=i then 1 else 0) else 0

structure SideEnd (n:Fin 5)(d:Decoded)(r:Fin 12)(o h idx:Nat)(side:Bool)(s t:MachineState)
    (out:Nat×Saved)(c:ExecCost):Prop where
 pc:t.pc=(if side then 0x39f0#64 else 0x38b8#64)
 ctl:TreeParent.Controller d r n o (h+1) idx (dest n) true t
 bank:bankNode t n side out.1
 keep:SideKeeps n side s t
 capture:Captures s t out.2
 bound:out.1<2^113*36079 ∧ ∀p∈out.2,p.2<2^113*36079
 count:∀i,slotCount i out.2=markCount d r o h idx side i
 price:c.cycles≤178*levelCap d r h+14
 calls:c.calls=levelCap d r h
 blocks:c.blocks=levelCap d r h
 low:c.steps≤c.cycles

theorem marked_count (d:Decoded)(r:Fin 12)(o h idx:Nat)(side:Bool)(v i:Nat) (fit:h+1≤rowDepth r):
 slotCount i (TreeChain.saves (sideSlot d r o h idx side) v)=markCount d r o h idx side i:=by
  have room:rowDepth r≤4:=(show ∀r:Fin 12,rowDepth r≤4 by decide +kernel) r
  let z:Fin 5:=⟨h+1,by omega⟩
  have small:=TreeParent.slotBound r z (by dsimp[z];omega) fit
  change TreeParent.slotNumber r (h+1)<49 at small
  unfold sideSlot TreeParent.branchSlot markCount wantSlot
  have eq:TreeParent.chooseCapture d r o (h+1) idx side=true ↔ o=ownerAt d r ∧ TreeParent.childIx idx side=((d.leaves r >>> h) ^^^ 1):=by
    simp only [TreeParent.chooseCapture,TreeTable.ownerMatch,TreeParent.sibling,Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel]
    exact ⟨fun e=>⟨e.1.symm,e.2.symm⟩,fun e=>⟨e.1.symm,e.2.symm⟩⟩
  by_cases pick:o=ownerAt d r ∧ TreeParent.childIx idx side=((d.leaves r >>> h) ^^^ 1)
  · simp [pick,eq.mpr pick,small,TreeChain.saves,TreeParent.slotNumber,openSlot,depthIndex,TreeParent.dt]
  · have no:TreeParent.chooseCapture d r o (h+1) idx side=false:=Bool.eq_false_iff.mpr (fun z=>pick (eq.mp z))
    simp [pick,no,TreeChain.saves]

theorem edge_finish {n:Fin 5}{d:Decoded}{r:Fin 12}{o h idx node:Nat}{side:Bool}{s:MachineState}
 (fit:h+1≤rowDepth r)(cap:levelCap d r h≤16)(value:node<cLimit)
 (pc:s.pc=0x39bc#64)(raw:TreeChain.Cursor false n (flat d.position) (sideTag r o h idx side) (levelCap d r h)
    (tap d r h) (sideSlot d r o h idx side) 0 node s)
 (row:s.getReg .x31=w r.val)(fixed:TreeParent.Fixed d r n o (h+1) idx s)
 (locals:TreeParent.Locals d r n o (h+1) idx (dest n) s)
 (destination:s.getReg .x8=TreeFrame.childBank n side)(flag:s.getReg .x24=if side then 0 else 1):
 SimRun signImage s (TreeChain.ideal false (flat d.position) (sideTag r o h idx side) (levelCap d r h)
      (tap d r h) node (sideSlot d r o h idx side)) (37*levelCap d r h+6+8) (SideEnd n d r o h idx side s):=by
  have room:rowDepth r≤4:=(show ∀r:Fin 12,rowDepth r≤4 by decide +kernel) r
  have pos:=TreeParent.capPos d.route r ⟨h+1,by omega⟩ (by simp) fit
  change 0<levelCap d r h at pos
  have head:s.pc=TreeChain.before false 0 (levelCap d r h):=by simpa only [TreeChain.before,if_neg (Nat.ne_of_lt pos),TreeChain.atLoop,Bool.false_eq_true,if_false] using pc
  have lim:tap d r h≤levelCap d r h:=Nat.sub_le _ _
  apply (TreeChain.run false n _ _ _ _ _ cap lim node value s raw head).then_steps_var (M:=8)
  rintro t out bill ⟨cut,hcut,save,endState⟩ _
  have footprint:=chain_frame endState.stored
  have F:TreeParent.Fixed d r n o (h+1) idx t:=fixed.keep (fun q hq=>endState.regs q (by
    exact (by decide : ∀u∈TreeParent.fixedRegs,u∉TreeChain.clobs false) q hq))
  have L:=locals.keep (chain_locals footprint)
  obtain ⟨steps,exit,bank,ctl,written⟩:=TreeParent.accept_child side t endState.pc F L
    ((endState.regs _ (by decide)).trans destination) ((endState.regs _ (by decide)).trans flag)
    ((endState.regs _ (by decide)).trans row)
  have wf:=bank_frame written
  obtain ⟨lo,mid,hi⟩:=endState.env.value
  refine ⟨8,8,_,le_rfl,steps,⟨exit,ctl,⟨bank.low.trans lo,bank.middle.trans mid,bank.high.trans hi⟩,
    (chain_keeps footprint).trans (bank_keeps wf),?_,⟨endState.bound,?_⟩,?_,?_,?_,?_,?_⟩⟩
  · rw [save];exact (captures_masked endState.stored).after (bank_open_unchanged wf)
  · rw [save];cases sideSlot d r o h idx side with
    | none=>simp [TreeChain.saves]
    | some j=>intro v present;have e:v=(j.val,cut):=by simpa [TreeChain.saves] using present
              rw [e];exact hcut
  · intro i;rw [save];exact marked_count d r o h idx side cut i fit
  · change bill.cycles+8≤_;have:=endState.price;omega
  · exact endState.calls
  · exact endState.blocks
  · change bill.steps+8≤bill.cycles+8;have:=endState.low;omega
#print axioms edge_finish
end
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Address
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev addSaves(a b:Nat×Saved):Nat×Saved:=(b.1,a.2++b.2)
abbrev following(d:Decoded)(r:Fin 12)(o h idx:Nat)(side:Bool)(a:Nat×Saved):OracleComp HashSpec (Nat×Saved):=
  addSaves a <$> TreeChain.ideal false (flat d.position) (sideTag r o h idx side) (levelCap d r h) (tap d r h) a.1 (sideSlot d r o h idx side)
def FollowPost(n:Fin 5)(d:Decoded)(r:Fin 12)(o h idx:Nat)(side:Bool)(start:MachineState)
    (a:Nat×Saved)(t:MachineState)(v:Nat×Saved)(c:ExecCost):Prop:=
 ∃ b fee, v=addSaves a b ∧ SideEnd n d r o h idx side (TreeParent.atCursor start) t b fee ∧ c=(⟨25,25,0,0⟩:ExecCost).add fee
theorem capBound (d:Decoded)(r:Fin 12)(h:Nat):levelCap d r h≤16:=by
  have K:depthIndex r h<5:=TreeParent.depthIndex r (h+1)
  exact (by decide +kernel : ∀(d:Bool)(r:Fin 12)(k:Fin 5),(rowCaps d r)[k.val]?.getD 0≤16)
     d.route r ⟨depthIndex r h,K⟩
theorem side_bind_ideal(d:Decoded)(r:Fin 12)(o h idx:Nat)(side:Bool)(next guards:Array Nat)(fit:h+1≤rowDepth r):
    sideIdeal d r o h idx next guards side=
      (treeM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) d r o next guards h (TreeParent.childIx idx side) >>= following d r o h idx side):=by
  have room:rowDepth r≤4:=(show ∀r:Fin 12,rowDepth r≤4 by decide +kernel) r
  let k:Fin 5:=⟨h+1,by omega⟩
  have slot:=TreeParent.toIdealSlot d r o idx k side (by dsimp[k];omega) fit
  change (sideSlot d r o h idx side).map (fun i=>(i.val,tap d r h))=issued d r o h (TreeParent.childIx idx side) at slot
  unfold sideIdeal following TreeChain.ideal
  simp only [map_eq_bind_pure_comp,Function.comp_def,slot]
  rfl

theorem following_run {d:Decoded}{r:Fin 12}{o h:Nat}{s t:MachineState}{out:Nat×Saved}{bill:ExecCost}
 (raw:BitVec 256)(decodeOk:decode raw=some d)(n:Fin 4)(idx:Fin 16)(side:Bool)(next guards:Array Nat)(fit:h+1≤rowDepth r)
 (call:TreeParent.Child d r (TreeParent.current n) o (h+1) idx.val (dest (TreeParent.current n)) side s)
 (table:TreeInputs.Input s d r next guards)
 (child:Output n.succ d r o h (TreeParent.childIx idx side) s t out bill):
 SimRun signImage t (following d r o h idx side out) (25+(37*levelCap d r h+6+8))
    (FollowPost (TreeParent.current n) d r o h idx side t out):=by
  have room:rowDepth r≤4:=(show ∀r:Fin 12,rowDepth r≤4 by decide +kernel) r
  let k:Fin 5:=⟨h+1,by omega⟩
  have live:depthIndex r h<(rowCaps d.route r).length:=by
    exact (by decide +kernel : ∀(b:Bool)(r:Fin 12)(z:Fin 5),0<z.val→z.val≤rowDepth r→TreeParent.dt r z<(rowCaps b r).length)
          d.route r k (by dsimp[k];omega) fit
  have digits: d.digits r (depthIndex r h)≤levelCap d r h := (decoded_digits raw d decodeOk r).1 _ live
  have cap:=capBound d r h
  have parent:=child_return n call child
  have atT:=table.keep (TreeInputs.static_frame n.succ child.frame)
  have leaf0: d.leaves r<256:=((decoded_limits raw d decodeOk).2.1 r).trans_le ((TreeLeafChild.indices r).trans (by decide))
  have branchData:=TreeParent.branchData r k.val atT.data (by change d.digits r (depthIndex r h)<256;omega)
  have dst:dest n.succ=TreeFrame.cell (TreeParent.current n) 128:=(by decide +kernel : ∀j:Fin 4,dest j.succ=TreeFrame.cell (TreeParent.current j) 128) n
  obtain ⟨step,pc,cursor,row,F,L,destination,flag,_⟩:=TreeParent.cursor k idx out.1 (flat d.position) parent branchData leaf0
    (dst ▸ child.node) (by dsimp[k];omega) fit digits atT.data.position
  have body:=edge_finish (n:=TreeParent.current n) (d:=d) (r:=r) (o:=o) (h:=h) (idx:=idx.val) (side:=side)
      fit cap child.bounded.1 pc cursor row F L destination flag
  apply (SimRun.steps_then step (SimRun.map (addSaves out) body)).conseq le_rfl
  rintro u v c ⟨fee,⟨b,post,ret⟩,_,cost⟩ _
  exact ⟨b,fee,ret,post,cost⟩

#print axioms following_run
end
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Address
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

private theorem next_index {idx h dep:Nat}(side:Bool)(fit:h+1≤dep)(room:idx<2^(dep-(h+1))):
    TreeParent.childIx idx side<2^(dep-h):=by
  calc TreeParent.childIx idx side<2^(dep-(h+1))*2:=by cases side <;>simp only [TreeParent.childIx,Bool.toNat_false,Bool.toNat_true,Nat.add_zero] <;>omega
       _=2^(dep-h):=by rw [←Nat.pow_succ];apply congrArg (fun z:Nat=>2^z);omega

theorem side_run {h:Nat}(ih:RunsAt h):SideRuns h:=by
  intro raw d hit r n levels owner idx owns idxRoom next guards s second material pc controller
  have dep:rowDepth r≤4:=(show ∀r:Fin 12,rowDepth r≤4 by decide +kernel) r
  let m:Fin 4:=⟨n.val,by omega⟩
  let i:Fin 16:=⟨idx,idxRoom.trans_le ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le _ _)).trans (TreeLeafChild.indices r))⟩
  have room:h+1≤rowDepth r:=by omega
  have cap:=capBound d r h
  obtain ⟨step,call,noWrites⟩:=TreeParent.call i pc controller
  let start:=TreeBlocks.Block.b38b8 s
  have childArgs:Args m.succ r owner h (TreeParent.childIx idx second) start:=by
    refine ⟨call.pc,?_,?_,?_,call.call.row,call.call.owner,?_,call.call.ix⟩
    · exact call.call.sp.trans ((by decide +kernel : ∀j:Fin 4,TreeFrame.frameSp (TreeParent.current j)=TreeFrame.entrySp j.succ) m)
    · exact call.ra.trans ((by decide +kernel : ∀j:Fin 4,0x38dc#64=returnPC j.succ) m)
    · exact call.dest.trans ((by decide +kernel : ∀j:Fin 4,TreeFrame.cell (TreeParent.current j) 128=dest j.succ) m)
    · simpa only [Nat.add_sub_cancel] using call.call.ht
  have childTable:TreeInputs.Input start d r next guards:=material.keep (fun x _=>noWrites x)
  have child:=ih raw d hit r m.succ (by change n.val+1+h=rowDepth r;omega)
    owner (TreeParent.childIx idx second) owns (next_index second room idxRoom) next guards start childTable childArgs
  have both:=child.bind (ideal₂:=following d r owner h i second) (m₂:=25+(37*levelCap d r h+6+8))
    (P₂:=fun a x _=>FollowPost (TreeParent.current m) d r owner h i second a x)
    (fun _ _ _ a _=>following_run raw hit m i second next guards room call childTable a.1)
  rw [side_bind_ideal d r owner h idx second next guards room]
  apply (SimRun.steps_then step both).conseq (by omega)
  rintro t out c ⟨fee,⟨mid,root,c1,c2,⟨post,cost1⟩,_,⟨b,price,rfl,endState,rfl⟩,_,rfl⟩,_,rfl⟩ _
  have K0:SideKeeps n second s start:=SideKeeps.unchanged noWrites
  have K1:=child_keeps (second:=second) m post.frame
  have K2:SideKeeps n second mid (TreeParent.atCursor mid):=SideKeeps.unchanged (fun _=>rfl)
  have kept:=((K0.trans K1).trans K2).trans endState.keep
  have count (j:Nat):slotCount j (root.2++b.2)=sideCount d r owner h (TreeParent.childIx idx second) j:=by
    rw [slotCount_append,post.slotCounts,endState.count]
  refine ⟨endState.pc,endState.ctl,endState.bank,kept.left,kept.spills,?_,?_,count,kept.frame,?_,?_,?_,?_⟩
  · have cA:Captures s mid root.2:=post.captures.before (fun _ _=>noWrites _)
    have cB:Captures mid t b.2:=endState.capture.before (fun _ _=>rfl)
    exact cA.append cB (fun j=> (count j.val).trans_le (side_unique d r owner h idx j.val second (by omega)))
  · refine ⟨endState.bound.1,?_⟩
    intro v hv
    rcases List.mem_append.mp hv with prior|more
    · exact post.bounded.2 v prior
    · exact endState.bound.2 v more
  · change 9+(c1.cycles+(25+price.cycles))≤_;have:=endState.price;omega
  · change 0+(c1.calls+(0+price.calls))=_;rw [post.calls,endState.calls];omega
  · change 0+(c1.blocks+(0+price.blocks))=_;rw [post.blocks,endState.blocks];omega
  · change 9+(c1.steps+(25+price.steps))≤9+(c1.cycles+(25+price.cycles));have:=post.steps;have:=endState.low;omega

#print axioms side_run
end
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
theorem top : TopCall:=topOfParts leaf_run (fun _ ih=>side_run ih) merge_run
#print axioms top
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

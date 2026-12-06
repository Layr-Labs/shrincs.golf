import ShrincsGolfCandidate.Caps2833.Forest.TreeMemory
import ShrincsGolfCandidate.Caps2833.Forest.TreeTableData
import ShrincsGolfCandidate.Caps2833.Forest.TreeFrameABI
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.Forest.PublicOuterFrame
import ShrincsGolfCandidate.Caps2833.Forest.TreeParentReloadCells
import ShrincsGolfCandidate.Caps2833.Forest.InnerSideChain
import ShrincsGolfCandidate.Caps2833.Forest.TreeHashInternalReq
import ShrincsGolfCandidate.Caps2833.Forest.SignerRowsBranch
import ShrincsGolfCandidate.Caps2833.Forest.TreeGuardPrepare
import ShrincsGolfCandidate.Caps2833.Forest.TreeChildRequest

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Args (n:Fin 5) (r:Fin 12) (owner height idx:Nat) (s:MachineState) : Prop where
  pc : s.pc=0x3708#64
  sp : s.getReg .x2=TreeFrame.entrySp n
  ra : s.getReg .x1=returnPC n
  dest : s.getReg .x10=TreeCall.dest n
  row : s.getReg .x11=w r.val
  ownerReg : s.getReg .x12=w owner
  hgt : s.getReg .x13=w height
  ix : s.getReg .x14=w idx
abbrev arrival (s:MachineState) (hit:Bool) := TreeTable.runState (TreeFrame.entered s) hit
structure Arrived (n:Fin 5) (d:Decoded) (r:Fin 12) (owner height idx:Nat) (next guards:Array Nat) (s t:MachineState) : Prop where
  ready : TreeTable.Ready d r n owner height idx (TreeFrame.entered s) t
  dest : (TreeFrame.entered s).getReg .x10=TreeCall.dest n
  spills : TreeFrame.Saved n s t
  input : TreeInputs.Input t d r next guards
  outside : ∀a,TreeFrame.Outside n a → t.getMem a=s.getMem a

theorem ingress (raw:BitVec 256)(d:Decoded)(hit:decode raw=some d)(r:Fin 12)(n:Fin 5)
    (owner:Nat)(height:Fin 5)(idx:Nat)(owns:owner<nOwners d r)(next guards:Array Nat)(s:MachineState)
    (material:TreeInputs.Input s d r next guards)(args:Args n r owner height.val idx s) :
    let hitOwner:=TreeTable.ownerMatch d r owner
    Steps signImage s (14+TreeTable.steps hitOwner) (14+TreeTable.cycles hitOwner) (arrival s hitOwner) ∧
      Arrived n d r owner height.val idx next guards s (arrival s hitOwner) :=by
  obtain ⟨stepE,E⟩:=TreeFrame.enter n s args.pc args.sp
  let e:=TreeFrame.entered s
  have P:TreeInputs.Pinned s e:=fun a p=>TreeFrame.outside_mem E a (TreeInputs.static_outside n p)
  have started:=material.keep P
  have I:TreeTable.Inputs e n r owner height.val idx:=⟨E.sp,(E.regs _ (by decide)).trans args.row,
    (E.regs _ (by decide)).trans args.ownerReg,(E.regs _ (by decide)).trans args.hgt,(E.regs _ (by decide)).trans args.ix⟩
  have B:=TreeLeafChild.owners d r
  have D:=decoded_limits raw d hit
  have O:=owner_path d D.1 D.2.1 r
  have L:=D.2.1 r
  have J:=TreeLeafChild.indices r
  obtain ⟨stepT,T⟩:=TreeTable.run e d r n ⟨owner,by omega⟩ height idx E.pc I started.data (by omega) (by omega)
  have cellInside:∀n:Fin 5,¬TreeFrame.Outside n (TreeFrame.cell n 88):=by unfold TreeFrame.Outside;decide +kernel
  have outside(a:Word)(far:TreeFrame.Outside n a): (arrival s (TreeTable.ownerMatch d r owner)).getMem a=s.getMem a:=by
    exact (T.mem a (fun eq=>cellInside n (eq ▸ far))).trans (TreeFrame.outside_mem E a far)
  refine ⟨stepE.trans stepT,T,(E.regs _ (by decide)).trans args.dest,?_,material.keep (fun a st=>outside a (TreeInputs.static_outside n st)),outside⟩
  apply TreeFrame.saved_of_mem E.saved
  intro q k h
  apply T.mem
  cases q <;> simp [TreeFrame.slot] at h <;> subst k <;> fin_cases n <;> decide

def stepsBound : Nat → Nat
 | 0 => 3200
 | h+1 => 2*stepsBound h+5000
def cyclesBound : Nat → Nat
 | 0 => 4000
 | h+1 => 2*cyclesBound h+8000
def RunsAt (h : Nat) : Prop := ∀(raw:BitVec 256)(d:Decoded),decode raw=some d → ∀(r:Fin 12)(n:Fin 5),
  n.val+h=rowDepth r → ∀(owner idx:Nat),owner<nOwners d r → idx<2^(rowDepth r-h) → ∀(next guards:Array Nat)(s:MachineState),
  TreeInputs.Input s d r next guards → Args n r owner h idx s →
  SimRun signImage s (treeM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) d r owner next guards h idx)
    (stepsBound h) (fun t out c=>Output n d r owner h idx s t out c ∧ c.cycles≤cyclesBound h)
#print axioms ingress
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Address
open OracleComp OracleSpec
set_option autoImplicit false
noncomputable section

abbrev depthIndex (r:Fin 12) (h:Nat) := rowDepth r-(h+1)
abbrev levelCap (d:Decoded)(r:Fin 12)(h:Nat) := (rowCaps d.route r)[depthIndex r h]?.getD 0
abbrev levelTag (r:Fin 12)(owner h:Nat) := 256*r.val+4096*owner+depthIndex r h*2^20
abbrev openSlot (r:Fin 12)(h:Nat) := offset r+(guarded r).toNat+depthIndex r h
abbrev wantSlot (d:Decoded)(r:Fin 12)(owner h child:Nat) := owner=ownerAt d r ∧ child=((d.leaves r >>> h) ^^^ 1)
abbrev issued (d:Decoded)(r:Fin 12)(owner h child:Nat) :=
  if wantSlot d r owner h child then some (openSlot r h,levelCap d r h-d.digits r (depthIndex r h)) else none
abbrev sideIdeal (d:Decoded)(r:Fin 12)(owner h idx:Nat)(next guards:Array Nat)(second:Bool) :
    OracleComp HashSpec (Nat×Saved) :=do
  let child:=TreeParent.childIx idx second
  let a←treeM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) d r owner next guards h child
  let (z,more)←chainOpen (fun q=>HashSpec.query q) (flat d.position) (12+levelTag r owner h+child*2^23) 28
    (levelCap d r h) a.1 (issued d r owner h child)
  return (z,a.2++more)

abbrev sideCount (d:Decoded)(r:Fin 12)(owner h child slot:Nat) :=
  (if owner=ownerAt d r ∧ child=d.leaves r >>> h then activeSlots (offset r) (rowDepth r) (guarded r) h slot else 0)+
  (if wantSlot d r owner h child then (if openSlot r h=slot then 1 else 0) else 0)
abbrev bankNode (s:MachineState)(n:Fin 5)(side:Bool)(x:Nat):=Inner.NodeMem s (TreeFrame.childBank n side) x
abbrev leftCell (n:Fin 5)(k:Fin 3):=TreeFrame.childBank n false+w (8*k.val)

structure BranchResult (n:Fin 5)(d:Decoded)(r:Fin 12)(owner h idx:Nat)(second:Bool)(s t:MachineState)
    (out:Nat×Saved)(c:ExecCost):Prop where
  pc : t.pc=(if second then 0x39f0#64 else 0x38b8#64)
  controller : TreeParent.Controller d r n owner (h+1) idx (dest n) true t
  bank : bankNode t n second out.1
  leftKeep : second=true → ∀k:Fin 3,t.getMem (leftCell n k)=s.getMem (leftCell n k)
  spills : ∀j k,TreeFrame.slot j=some k → t.getMem (TreeFrame.cell n k)=s.getMem (TreeFrame.cell n k)
  captures : Captures s t out.2
  bounded : out.1<2^113*36079 ∧ ∀p∈out.2,p.2<2^113*36079
  counts : ∀slot,slotCount slot out.2=sideCount d r owner h (TreeParent.childIx idx second) slot
  frame : MemEqOutside (writes n) s t
  cycles : c.cycles≤cyclesBound h+3300
  calls : c.calls=treeFee d.route r h+levelCap d r h
  blocks : c.blocks=treeFee d.route r h+levelCap d r h
  low : c.steps≤c.cycles

def SideRuns (h:Nat) : Prop := ∀(raw:BitVec 256)(d:Decoded),decode raw=some d → ∀(r:Fin 12)(n:Fin 5),
  n.val+(h+1)=rowDepth r → ∀(owner idx:Nat),owner<nOwners d r → idx<2^(rowDepth r-(h+1)) →
  ∀(next guards:Array Nat)(s:MachineState)(second:Bool),TreeInputs.Input s d r next guards → s.pc=0x38b8#64 →
  TreeParent.Controller d r n owner (h+1) idx (dest n) second s →
  SimRun signImage s (sideIdeal d r owner h idx next guards second) (stepsBound h+1850)
    (BranchResult n d r owner h idx second s)

theorem side_join_count (d:Decoded)(r:Fin 12)(owner h idx slot:Nat)(room:h<rowDepth r) :
    sideCount d r owner h (TreeParent.childIx idx false) slot+sideCount d r owner h (TreeParent.childIx idx true) slot=
    (if owner=ownerAt d r ∧idx=d.leaves r >>> (h+1) then activeSlots (offset r) (rowDepth r) (guarded r) (h+1) slot else 0):=by
  simp only [sideCount,TreeParent.childIx,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,wantSlot]
  by_cases own:owner=ownerAt d r
  · simp only [own,true_and,join_counts,Nat.shiftRight_succ,activeSlots_succ (offset r) (rowDepth r) (guarded r) h slot room,
      openSlot,depthIndex]
  · simp [own]

theorem side_unique (d:Decoded)(r:Fin 12)(owner h idx slot:Nat)(second:Bool)(room:h<rowDepth r):
    sideCount d r owner h (TreeParent.childIx idx second) slot≤1:=by
  have E:=side_join_count d r owner h idx slot room
  have B:(if owner=ownerAt d r ∧ idx=d.leaves r >>> (h+1) then activeSlots (offset r) (rowDepth r) (guarded r) (h+1) slot else 0)≤1:=by
    simp only [activeSlots];split <;> first | split <;> decide | decide
  cases second <;> omega
#print axioms side_join_count
end
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base TreeTable
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev slotNumber (j:Fin 12) (h:Nat) :=offset j+(guarded j).toNat+dt j h
abbrev tap (d:Decoded) (j:Fin 12) (h:Nat) :=capN d j (dt j h)-d.digits j (dt j h)
abbrev edgePrefix (j:Fin 12) (owner h:Nat) :=256*j.val+4096*owner+dt j h*2^20
abbrev edgeTag (j:Fin 12) (owner h c:Nat) :=12+edgePrefix j owner h+c*2^23
abbrev mergeTag (j:Fin 12) (owner h idx:Nat) :=16+edgePrefix j owner h+idx*2^23
theorem slotBound : ∀(j:Fin 12)(h:Fin 5),0<h.val → h.val≤rowDepth j.val → slotNumber j h <49 :=by decide +kernel
theorem capPos : ∀(r:Bool)(j:Fin 12)(h:Fin 5),0<h.val → h.val≤rowDepth j.val →
    0<((rowCaps r j)[dt j h]?.getD 0) :=by decide +kernel
def branchSlot (d:Decoded) (j:Fin 12) (owner h idx:Nat) (second:Bool) : Option (Fin 49) :=
  if chooseCapture d j owner h idx second then
    if small:slotNumber j h<49 then some ⟨_,small⟩ else none
  else none
theorem slotAddress (d:Decoded) (j:Fin 12) (owner idx:Nat) (h:Fin 5) (second:Bool) (pos:0<h.val) (fit:h.val≤rowDepth j.val) :
    markedPtr d j owner h idx second=TreeChain.addrOf (branchSlot d j owner h idx second) :=by
  by_cases b:chooseCapture d j owner h idx second=true
  · have own:ownerMatch d j owner=true:=(Bool.and_eq_true_iff.mp b).1
    simp only [markedPtr,branchSlot,b,if_true,dif_pos (slotBound j h pos fit),TreeChain.addrOf,
      Option.elim_some,selPtr,own]
    exact (show ∀(r:Fin 12)(k:Fin 5),slotPtr r+captureStep r k=w (0x190000+24*slotNumber r k) by decide +kernel) j h
  · simp [markedPtr,branchSlot,b,TreeChain.addrOf]
theorem toIdealSlot (d:Decoded) (j:Fin 12) (owner idx:Nat) (h:Fin 5) (second:Bool) (pos:0<h.val) (fit:h.val≤rowDepth j.val) :
    (branchSlot d j owner h idx second).map (fun i=>(i.val,tap d j h)) =
    if owner=ownerAt d j ∧ childIx idx second=((d.leaves j >>> (h.val-1)) ^^^ 1) then some (slotNumber j h,tap d j h) else none :=by
  have small:=slotBound j h pos fit
  by_cases a:owner=ownerAt d j <;> by_cases b:childIx idx second=((d.leaves j >>> (h.val-1)) ^^^ 1)
  · simp [branchSlot,chooseCapture,ownerMatch,sibling,a,b,small]
  · have ne:=Ne.symm b;simp [branchSlot,chooseCapture,ownerMatch,sibling,a,b,ne,small]
  · have ne:=Ne.symm a;simp [branchSlot,chooseCapture,ownerMatch,sibling,a,ne,b,small]
  · have ne:=Ne.symm a;simp [branchSlot,chooseCapture,ownerMatch,sibling,a,ne,b,small]
theorem maskDiff (cap dig:Nat) (a:dig≤cap) (b:cap<256) :
    (w cap-w dig) &&& 0xffffffff#64 = w (cap-dig) :=by
  have H:w cap=w (cap-dig)+w dig:=by rw [←BitVec.ofNat_add];congr 1;omega
  have K:w cap-w dig=w (cap-dig):=by rw [H];bv_omega
  rw [K];exact (show ∀i:Fin 256,w i.val &&& 0xffffffff#64=w i.val by decide +kernel) ⟨_,by omega⟩
theorem tagWord (j:Fin 12) (owner h:Nat) (c:Fin 32):
    pairTag j owner h+(w c.val <<< 23) = w (edgeTag j owner h c.val) :=by
  have shift : (w c.val <<< 23)=w (c.val*2^23):=(show ∀i:Fin 32,(w i.val <<< 23)=w (i.val*2^23) by decide +kernel) c
  rw [shift]
  change ((w (dt j h*2^20)+w (4096*owner+256*j.val))+w 12)+w (c.val*2^23)=_
  repeat rw [←BitVec.ofNat_add]
  congr 1
  unfold edgeTag edgePrefix
  omega
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base TreeTable
open Forest.TreeBlocks.Block
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev afterRegs : List Reg := [.x5,.x15,.x16,.x17,.x31]
theorem cursor_step {d:Decoded} {j:Fin 12} {n:Fin 5} {owner:Nat} (h:Fin 5) (idx:Fin 16) {out:Word} {second:Bool}
    (node pos:Nat) {s:MachineState}
    (C:ChainStart d j n owner h.val idx.val out second (nodeLo node) (nodeMiddle node false) (nodeHigh node false) s)
    (ht:0<h.val) (fit:h.val≤rowDepth j.val) (dig:d.digits j (dt j h)≤capN d j (dt j h))
    (position:s.getMem 0x1b00d8#64=w pos) :
    let t:=b391c s
    Steps signImage s 9 9 t ∧ t.pc=0x39bc#64 ∧
    TreeChain.Cursor false n pos (edgeTag j owner h (childIx idx second)) (capN d j (dt j h)) (tap d j h)
      (branchSlot d j owner h idx second) 0 node t ∧ t.getReg .x31=w j ∧
    Fixed d j n owner h.val idx.val t ∧ Locals d j n owner h.val idx.val out t ∧
    t.getReg .x8=TreeFrame.childBank n second ∧ (t.getReg .x24=if second then 0 else 1) ∧
    (∀a,t.getMem a=s.getMem a) :=by
  let t:=b391c s
  have P:0<capN d j (dt j h):=capPos d.route j h ht fit
  have p:s.pc=0x391c#64:=by simpa only [if_neg (by omega : capN d j (dt j h)≠0)] using C.pc
  have E:=b391c_steps s p (by simp [Result.obligs,b391cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,C.fixed.sp] <;>fin_cases n <;>decide +kernel)
  have readMask:s.getMem (s.getReg .x2+48#64)=0xffffffff#64:=by rw [C.fixed.sp];exact C.locals.unsigned
  have readTag:s.getMem (s.getReg .x2+40#64)=pairTag j owner h:=by rw [C.fixed.sp];exact C.locals.chainTag
  have tick:(s.getReg .x17-s.getReg .x13) &&& s.getMem (s.getReg .x2+48#64)=w (tap d j h):=by
    rw [C.cap,C.digit,readMask];exact maskDiff _ _ dig (caps_small d.route j ⟨_,depthIndex j h⟩)
  have stop:t.getReg .x17=TreeChain.countW (tap d j h) (capN d j (dt j h)):=by
    change ((s.getReg .x17-s.getReg .x13) &&& s.getMem (s.getReg .x2+48#64))-s.getReg .x17=_
    rw [tick,C.cap]
  have ctag:t.getReg .x16=w (edgeTag j owner h (childIx idx second)):=by
    change s.getMem (s.getReg .x2+40#64)+(s.getReg .x9 <<< 23)=_
    rw [readTag,C.index]
    exact tagWord j owner h ⟨_,(show ∀(i:Fin 16)(z:Bool),childIx i.val z<32 by decide +kernel) idx second⟩
  have rd:t.getReg .x13=w (capN d j (dt j h)-tap d j h):=by rw [show t.getReg .x13=w (d.digits j (dt j h)) from C.digit];congr 1;unfold tap;omega
  have cnt:t.getReg .x15=TreeChain.countW (tap d j h) 0:=by
    change (s.getReg .x17-s.getReg .x13) &&& s.getMem (s.getReg .x2+48#64)=w _-0#64
    rw [tick,BitVec.sub_zero]
  have F:Fixed d j n owner h.val idx.val t:=by
    apply C.fixed.keep
    intro q hq;exact SymState.regsPreserved (st:=b391cSym.res.st) (clob:=afterRegs) (by decide) s _ q (by
      intro qcl
      have dis:∀r∈fixedRegs,r∉afterRegs:=by decide
      exact dis q hq qcl)
  refine ⟨E,rfl,⟨⟨F.sp,F.fs,position,F.divisor,F.coeff,F.mask,F.increment,stop,C.capture.trans (slotAddress d j owner idx h second ht fit),rd⟩,cnt,?_,⟨C.low,C.middle,C.high⟩⟩,
    C.rowCopy,F,C.locals.keep (fun _=>rfl),C.writeTo,C.flag,fun _=>rfl⟩
  change t.getReg .x16=w (edgeTag j owner h (childIx idx second)+0*2^28)
  rw [Nat.zero_mul,Nat.add_zero,ctag]
#print axioms cursor_step
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base TreeTable
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev hashSp : ∀n:Fin 5,TreeHash.scratch n=TreeFrame.frameSp n:=by decide +kernel
theorem hashCell (n:Fin 5) (k:Nat) : TreeHash.addr n k=TreeFrame.cell n k:=by
  change TreeHash.scratch n+w k=TreeFrame.frameSp n+w k
  rw [hashSp]
theorem pair_input {d:Decoded} {j:Fin 12} {n:Fin 5} {owner h:Nat} {out:Word} {s:MachineState} {p x y:Nat}
    (idx:Fin 16) (ctl:Controller d j n owner h idx.val out true s)
    (left:Inner.NodeMem s (TreeFrame.childBank n false) x) (right:Inner.NodeMem s (TreeFrame.childBank n true) y)
    (position:s.getMem 0x1b00d8#64=w p) : TreeHash.InternalInput s n p (mergeTag j owner h idx.val) x y :=by
  have K:=ctl.locals
  refine ⟨ctl.fixed.sp.trans (hashSp n).symm,ctl.fixed.fs,position,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [hashCell]
    change loc s n 8+loc s n 24+((loc s n 16 <<< 32) >>> 9)+16#64=_
    rw [K.shift,K.tagBase,K.index]
    have sh:((w idx.val <<< 32) >>> 9)=w (idx.val*2^23):=
      (show ∀i:Fin 16,((w i.val <<< 32) >>> 9)=w (i.val*2^23) by decide +kernel) idx
    rw [sh]
    change w (dt j h*2^20)+w (4096*owner+256*j.val)+w (idx.val*2^23)+w 16=_
    repeat rw [←BitVec.ofNat_add]
    congr 1;unfold mergeTag edgePrefix;omega
  · rw [hashCell];exact left.1
  · rw [hashCell,show TreeFrame.cell n 160=TreeFrame.childBank n false+8#64 from
       (show ∀k:Fin 5,TreeFrame.cell k 160=TreeFrame.childBank k false+8#64 by decide +kernel) n];exact left.2.1
  · rw [hashCell,show TreeFrame.cell n 168=TreeFrame.childBank n false+16#64 from
       (show ∀k:Fin 5,TreeFrame.cell k 168=TreeFrame.childBank k false+16#64 by decide +kernel) n];exact left.2.2
  · rw [hashCell];exact right.1
  · rw [hashCell,show TreeFrame.cell n 184=TreeFrame.childBank n true+8#64 from
       (show ∀k:Fin 5,TreeFrame.cell k 184=TreeFrame.childBank k true+8#64 by decide +kernel) n];exact right.2.1
  · rw [hashCell,show TreeFrame.cell n 192=TreeFrame.childBank n true+16#64 from
       (show ∀k:Fin 5,TreeFrame.cell k 192=TreeFrame.childBank k true+16#64 by decide +kernel) n];exact right.2.2
#print axioms pair_input
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base TreeTable
open Forest.TreeBlocks.Block
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev atCursor (s:MachineState):=b391c (reloaded s)
theorem cursor {d:Decoded} {j:Fin 12} {n:Fin 5} {owner:Nat} (h:Fin 5) (idx:Fin 16) {out:Word} {second:Bool}
    (node pos:Nat) {s:MachineState} (R:Returned d j n owner h.val idx.val out second s)
    (D:BranchData s d j h.val) (lf:d.leaves j<256) (nodeMem:Inner.NodeMem s (TreeFrame.cell n 128) node)
    (ht:0<h.val) (fit:h.val≤rowDepth j.val) (dig:d.digits j (dt j h)≤capN d j (dt j h))
    (position:s.getMem 0x1b00d8#64=w pos) :
    let t:=atCursor s
    Steps signImage s 25 25 t ∧ t.pc=0x39bc#64 ∧
    TreeChain.Cursor false n pos (edgeTag j owner h (childIx idx second)) (capN d j (dt j h)) (tap d j h)
      (branchSlot d j owner h idx second) 0 node t ∧ t.getReg .x31=w j ∧
    Fixed d j n owner h.val idx.val t ∧ Locals d j n owner h.val idx.val out t ∧
    t.getReg .x8=TreeFrame.childBank n second ∧ (t.getReg .x24=if second then 0 else 1) ∧
    (∀a,t.getMem a=s.getMem a) :=by
  obtain ⟨step1,post,mem⟩:=reload idx R D lf ⟨nodeMem.1,nodeMem.2.1,nodeMem.2.2⟩
  obtain ⟨step2,pc,ready,row,fix,L,bank,flag,mem2⟩:=cursor_step h idx node pos post ht fit dig ((mem _).trans position)
  exact ⟨step1.trans step2,pc,ready,row,fix,L,bank,flag,fun a=>(mem2 a).trans (mem a)⟩

theorem acceptBank {d:Decoded} {j:Fin 12} {n:Fin 5} {owner h idx node:Nat} {out:Word} (second:Bool) (s:MachineState)
    (pc:s.pc=0x3898#64) (F:Fixed d j n owner h idx s) (L:Locals d j n owner h idx out s)
    (dst:s.getReg .x8=TreeFrame.childBank n second) (flag:s.getReg .x24=if second then 0 else 1)
    (row:s.getReg .x31=w j) (value:TreeChain.valAt false s node) :
    let t:=b3898 s
    Steps signImage s 8 8 t ∧ t.pc=(if second then 0x39f0#64 else 0x38b8#64) ∧
    Inner.NodeMem t (TreeFrame.childBank n second) node ∧ Controller d j n owner h idx out true t ∧
    (∀a,a≠TreeFrame.childBank n second → a≠TreeFrame.childBank n second+8#64 → a≠TreeFrame.childBank n second+16#64 →
      t.getMem a=s.getMem a) :=by
  obtain ⟨E,P,B,ctl,mem⟩:=accept_child second s pc F L dst flag row
  exact ⟨E,P,⟨B.low.trans value.1,B.middle.trans value.2.1,B.high.trans value.2.2⟩,ctl,mem⟩
#print axioms cursor
#print axioms acceptBank
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev before (g : Bool) (j cap : Nat) := if j=cap then atEnd g else atLoop g
abbrev chain (g : Bool) (pos tag j node len : Nat) :=
  chainM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) pos tag (shift g) j node len

theorem single (g : Bool) (n : Fin 5) (pos tag cap tap j node : Nat) (slot : Option (Fin 49))
    (s : MachineState) (pr : Cursor g n pos tag cap tap slot j node s) (pc : s.pc=atLoop g)
    (small : cap≤16) (room : j<cap) (fits : tap≤cap) :
    SimRun signImage s (qQuery (nodeQuery pos (tag+j*2^(shift g)) node 0 false)) 37
      (fun t ans c=>Cursor g n pos tag cap tap slot (j+1) (project false ans) t ∧ t.pc=before g (j+1) cap ∧
        RegsPreserved (clobs g) s t ∧ Masked g n s t (if j=tap then mkClip slot node else none) ∧
        c.cycles≤178 ∧ c.calls=1 ∧ c.blocks=1 ∧ c.steps≤c.cycles) := by
  obtain ⟨a,k,T,cost,ap,env,keep,clip⟩:=choose g false n s pos tag cap tap j node slot pr pc (by intro h;contradiction) fits small (Nat.le_of_lt room)
  have P:=hash_advance g n a pos tag cap tap j node slot env ap small room fits
  apply (SimRun.steps_then T P).conseq (by omega)
  rintro t x c ⟨fee,⟨done,next,regs,mem,rfl⟩,_,rfl⟩ _
  exact ⟨done,next,fun z hz=>(regs z hz).trans (keep z),masked_right clip mem,by change k+172≤178;omega,
     rfl,rfl,by change k+31≤k+172;omega⟩

theorem dry (g : Bool) (n : Fin 5) (pos tag cap tap : Nat) (slot : Option (Fin 49)) (small : cap≤16)
    (fits : tap≤cap) (len : Nat) : ∀j,j+len≤cap → (∀k,j≤k → k<j+len → k≠tap ∨ slot=none) →
    ∀node,node<cLimit → ∀s,Cursor g n pos tag cap tap slot j node s → s.pc=before g j cap →
    SimRun signImage s (chain g pos tag j node len) (37*len)
      (fun t out c=>Cursor g n pos tag cap tap slot (j+len) out t ∧ t.pc=before g (j+len) cap ∧
        RegsPreserved (clobs g) s t ∧ Masked g n s t none ∧ c.cycles≤178*len ∧ c.calls=len ∧ c.blocks=len ∧
        c.steps≤c.cycles ∧ out<cLimit) := by
  induction len with
  | zero =>
    intro j bound skipTap node hv s env pc
    apply (SimRun.of_steps_val node (Steps.refl (image:=signImage) s)).conseq (Nat.le_refl _)
    rintro t x fee ⟨rfl,rfl,rfl⟩ _
    exact ⟨env,pc,fun _ _=>rfl,fun _ _=>rfl,Nat.le_refl _,rfl,rfl,Nat.le_refl _,hv⟩
  | succ len ih =>
    intro j bound skipTap node hv s env pc
    have room : j<cap := by omega
    rw [before,if_neg (Nat.ne_of_lt room)] at pc
    have P:=single g n pos tag cap tap j node slot s env pc small room fits
    have nob : (if j=tap then mkClip slot node else none)=none := by
      rcases skipTap j (Nat.le_refl _) (by omega) with distinct|empty
      · exact if_neg distinct
      · simp [empty,mkClip]
    change SimRun signImage s (qQuery (nodeQuery pos (tag+j*2^(shift g)) node 0 false) >>=
      fun ans=>chain g pos tag (j+1) (project false ans) len) _ _
    have eq : j+(len+1)=j+1+len:=by omega
    rw [eq]
    refine (P.bind (ideal₂:=fun ans=>chain g pos tag (j+1) (project false ans) len)
      (P₂:=fun a _ _ t x c=>Cursor g n pos tag cap tap slot (j+1+len) x t ∧ t.pc=before g (j+1+len) cap ∧
        RegsPreserved (clobs g) a t ∧ Masked g n a t none ∧ c.cycles≤178*len ∧ c.calls=len ∧ c.blocks=len ∧ c.steps≤c.cycles ∧ x<cLimit)
      (m₂:=37*len) ?_).conseq (by omega) ?_
    · rintro a ans fee ⟨e,pp,_⟩ _
      exact ih (j+1) (by omega) (fun k ka kb=>skipTap k (by omega) (by omega))
        (project false ans) (project_lt false ans) a e pp
    · rintro t x c ⟨a,y,c1,c2,⟨_,_,p,f,u,ac,b,lo⟩,_,⟨done,ep,q,mem,v,bc,b2,l2,hx⟩,_,rfl⟩ _
      rw [nob] at f
      exact ⟨done,ep,fun z hz=>(q z hz).trans (p z hz),masked_right f mem,by change c1.cycles+c2.cycles≤_;omega,
        by change c1.calls+c2.calls=_;omega,by change c1.blocks+c2.blocks=_;omega,by change c1.steps+c2.steps≤c1.cycles+c2.cycles;omega,hx⟩
#print axioms dry
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChain
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
structure End (g : Bool) (n : Fin 5) (pos tag cap tap : Nat) (slot : Option (Fin 49)) (s t : MachineState)
    (out : Nat) (clip : Clip) (len : Nat) (c : ExecCost) : Prop where
  env : Cursor g n pos tag cap tap slot cap out t
  pc : t.pc=atRet g
  regs : RegsPreserved (clobs g) s t
  stored : Masked g n s t clip
  price : c.cycles≤178*len+6
  calls : c.calls=len
  blocks : c.blocks=len
  low : c.steps≤c.cycles
  bound : out<cLimit

theorem finish_dry (g : Bool) (n : Fin 5) (pos tag cap tap : Nat) (slot : Option (Fin 49)) (small : cap≤16)
    (fits : tap≤cap) (j len : Nat) (endAt : j+len=cap) (skipTap : ∀k,j≤k → k<j+len → k≠tap ∨ slot=none)
    (node : Nat) (hv : node<cLimit) (s : MachineState) (pr : Cursor g n pos tag cap tap slot j node s) (pc : s.pc=before g j cap) :
    SimRun signImage s (chain g pos tag j node len) (37*len+6) (fun t x c=>
      End g n pos tag cap tap slot s t x (if cap=tap then mkClip slot x else none) len c) := by
  have P:=dry g n pos tag cap tap slot small fits len j endAt.le skipTap node hv s pr pc
  apply P.then_steps_var (M:=6)
  rintro a x c ⟨env,ap,kept,empty,paid,calls,blocks,lo,hx⟩ _
  rw [endAt] at env ap
  rw [before,if_pos rfl] at ap
  obtain ⟨t,k,E,price,ep,final,reg,capNow⟩:=choose g true n a pos tag cap tap cap x slot env ap (fun _=>rfl) fits small le_rfl
  refine ⟨k,k,t,price,E,final,ep,fun z hz=>(reg z).trans (kept z hz),masked_concat empty capNow,?_,?_,?_,?_,hx⟩
  · change c.cycles+k≤_;omega
  · simpa only [ExecCost.add,Nat.add_zero] using calls
  · simpa only [ExecCost.add,Nat.add_zero] using blocks
  · change c.steps+k≤c.cycles+k;omega

theorem after_tap (g : Bool) (n : Fin 5) (pos tag cap tap : Nat) (i : Fin 49) (small : cap≤16) (fits : tap≤cap)
    (node : Nat) (hv : node<cLimit) (s : MachineState) (pr : Cursor g n pos tag cap tap (some i) tap node s) (pc : s.pc=before g tap cap) :
    SimRun signImage s (chain g pos tag tap node (cap-tap)) (37*(cap-tap)+6) (fun t x c=>
      End g n pos tag cap tap (some i) s t x (some (i,node)) (cap-tap) c) := by
  by_cases zero : tap=cap
  · subst tap
    simp only [Nat.sub_self]
    have Q:=choose g true n s pos tag cap cap cap node (some i) pr (by change s.pc=atEnd g;rw [before,if_pos rfl] at pc;exact pc)
      (fun _=>rfl) le_rfl small le_rfl
    obtain ⟨t,k,S,price,ep,env,reg,mask⟩:=Q
    apply (SimRun.of_steps_val node S).conseq (by omega)
    rintro u x c ⟨rfl,rfl,rfl⟩ _
    rw [if_pos rfl] at mask
    exact ⟨env,ep,fun z _=>reg z,mask,by simpa only [Nat.mul_zero,Nat.zero_add] using price,rfl,rfl,le_rfl,hv⟩
  · have lt : tap<cap:=by omega
    rw [before,if_neg zero] at pc
    let rem:=cap-(tap+1)
    have size : cap-tap=rem+1:=by dsimp only [rem];omega
    have reach : tap+1+rem=cap:=by dsimp only [rem];omega
    rw [size]
    have P:=single g n pos tag cap tap tap node (some i) s pr pc small lt fits
    change SimRun signImage s (qQuery (nodeQuery pos (tag+tap*2^(shift g)) node 0 false) >>=
      fun ans=>chain g pos tag (tap+1) (project false ans) rem) _ _
    refine (P.bind (ideal₂:=fun ans=>chain g pos tag (tap+1) (project false ans) rem)
      (P₂:=fun a _ _ t x c=>End g n pos tag cap tap (some i) a t x none rem c) (m₂:=37*rem+6) ?_).conseq (by omega) ?_
    · rintro a ans c ⟨env,ap,_⟩ _
      have Q:=finish_dry g n pos tag cap tap (some i) small fits (tap+1) rem reach
        (fun k ka _=>Or.inl (by omega)) (project false ans) (project_lt false ans) a env ap
      simpa only [if_neg (Ne.symm zero)] using Q
    · rintro t x c ⟨a,y,c1,c2,⟨_,_,regs,capMem,p1,a1,b1,l1⟩,_,d,_,rfl⟩ _
      rw [if_pos rfl] at capMem
      refine ⟨d.env,d.pc,fun z hz=>(d.regs z hz).trans (regs z hz),masked_right capMem d.stored,?_,?_,?_,?_,d.bound⟩
      · have p2:=d.price;change c1.cycles+c2.cycles≤_;omega
      · have a2:=d.calls;change c1.calls+c2.calls=_;omega
      · have b2:=d.blocks;change c1.blocks+c2.blocks=_;omega
      · have l2:=d.low;change c1.steps+c2.steps≤c1.cycles+c2.cycles;omega
#print axioms after_tap
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChain
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev saves (slot : Option (Fin 49)) (x : Nat) : Saved := (slot.map (fun i=>(i.val,x))).toList
abbrev ideal (g : Bool) (pos tag cap tap node : Nat) (slot : Option (Fin 49)) :=
  chainOpen (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) pos tag (shift g) cap node (slot.map (fun i=>(i.val,tap)))
def ResultAt (g : Bool) (n : Fin 5) (pos tag cap tap : Nat) (slot : Option (Fin 49)) (s t : MachineState) (out : Nat×Saved) (c : ExecCost) :=
  ∃cut,cut<cLimit ∧ out.2=saves slot cut ∧ End g n pos tag cap tap slot s t out.1 (mkClip slot cut) cap c

theorem run (g : Bool) (n : Fin 5) (pos tag cap tap : Nat) (slot : Option (Fin 49))
    (small : cap≤16) (fits : tap≤cap) (node : Nat) (hv : node<cLimit)
    (s : MachineState) (pr : Cursor g n pos tag cap tap slot 0 node s) (pc : s.pc=before g 0 cap) :
    SimRun signImage s (ideal g pos tag cap tap node slot) (37*cap+6) (ResultAt g n pos tag cap tap slot s) := by
  cases slot with
  | none =>
    have P:=finish_dry g n pos tag cap tap none small fits 0 cap (Nat.zero_add _) (by intros;exact Or.inr rfl) node hv s pr pc
    have H:=SimRun.map (fun x : Nat=>(x,([]:Saved))) P
    have eq : ideal g pos tag cap tap node none=(fun x : Nat=>(x,([]:Saved))) <$> chain g pos tag 0 node cap := by
      rw [map_eq_bind_pure_comp];rfl
    rw [eq]
    apply H.conseq le_rfl
    rintro t x c ⟨y,post,rfl⟩ _
    refine ⟨node,hv,rfl,?_⟩
    simpa only [mkClip,Option.map_none,ite_self] using post
  | some i =>
    have P:=dry g n pos tag cap tap (some i) small fits tap 0 (by omega)
      (fun k _ h=>Or.inl (by omega)) node hv s pr pc
    let next (cut : Nat) := (fun x : Nat=>(x,[(i.val,cut)])) <$> chain g pos tag tap cut (cap-tap)
    have eq : ideal g pos tag cap tap node (some i)=(chain g pos tag 0 node tap >>= next) := by
      simp only [ideal,Option.map_some,chainOpen,min_eq_left fits,next,map_eq_bind_pure_comp,Function.comp_def,chain]
    rw [eq]
    refine (P.bind (ideal₂:=next) (P₂:=fun a cut _ t out c=> out.2=[(i.val,cut)] ∧
      End g n pos tag cap tap (some i) a t out.1 (some (i,cut)) (cap-tap) c)
      (m₂:=37*(cap-tap)+6) ?_).conseq (by omega) ?_
    · rintro a cut c ⟨env,ap,_,_,_,_,_,_,hv⟩ _
      have Q:=after_tap g n pos tag cap tap i small fits cut hv a (by simpa only [Nat.zero_add] using env)
        (by simpa only [Nat.zero_add] using ap)
      apply (SimRun.map (fun x : Nat=>(x,[(i.val,cut)])) Q).conseq le_rfl
      rintro t out c ⟨x,done,rfl⟩ _
      exact ⟨rfl,done⟩
    · rintro t out c ⟨a,cut,c1,c2,⟨_,_,regs,empty,p1,a1,b1,l1,hv⟩,_,⟨values,done⟩,_,rfl⟩ _
      refine ⟨cut,hv,values,done.env,done.pc,fun z hz=>(done.regs z hz).trans (regs z hz),
        masked_concat empty done.stored,?_,?_,?_,?_,done.bound⟩
      · have p2:=done.price;change c1.cycles+c2.cycles≤_;omega
      · have a2:=done.calls;change c1.calls+c2.calls=_;omega
      · have b2:=done.blocks;change c1.blocks+c2.blocks=_;omega
      · have l2:=done.low;change c1.steps+c2.steps≤c1.cycles+c2.cycles;omega
#print axioms run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChain
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

abbrev cell(i:Fin 49)(k:Fin 3):Word:=Inner.openAddr i.val+w (8*k.val)
abbrev SameOpen(s t:MachineState):Prop:=∀i k,t.getMem (cell i k)=s.getMem (cell i k)
abbrev piece(x:Nat)(k:Fin 3):Word:=if k=0 then nodeLo x else if k=1 then nodeMiddle x false else nodeHigh x false

theorem node_iff {s:MachineState}{i:Fin 49}{x:Nat}:
    Inner.NodeMem s (Inner.openAddr i.val) x ↔ ∀k,s.getMem (cell i k)=piece x k:=by
  constructor
  · rintro ⟨hl,hm,hh⟩ k
    fin_cases k
    · simpa [cell,w,piece] using hl
    · exact hm
    · exact hh
  · intro rows
    refine ⟨?_,rows 1,rows 2⟩
    simpa [piece,cell,w] using rows 0

theorem node_keep {s t:MachineState}{i:Fin 49}{x:Nat}(old:Inner.NodeMem s (Inner.openAddr i.val) x)
    (keep:∀k,t.getMem (cell i k)=s.getMem (cell i k)):Inner.NodeMem t (Inner.openAddr i.val) x:=
  node_iff.mpr (fun k=>(keep k).trans (node_iff.mp old k))

theorem Captures.unchanged {s t:MachineState}(keep:SameOpen s t):Captures s t []:=fun i=>keep i
theorem Captures.refl (s:MachineState):Captures s s []:=Captures.unchanged (fun _ _=>rfl)

private theorem none_iff (xs:Saved)(i:Nat):
   xs.find? (fun p=>decide (p.1=i))=none ↔ slotCount i xs=0:=by
  induction xs with
  | nil=>simp
  | cons g xs ih=>
    by_cases hit:g.1=i <;>simp [List.find?_cons,slotCount,List.filter_cons,hit,slotCount] at ih ⊢ <;>assumption

theorem Captures.append {s t u:MachineState}{a b:Saved}
    (first:Captures s t a)(second:Captures t u b)(once:∀i:Fin 49,slotCount i.val (a++b)≤1):Captures s u (a++b):=by
  intro i
  have A:=first i;have B:=second i
  dsimp only at A B ⊢
  rw [List.find?_append]
  cases left:a.find? (fun g=>decide (g.1=i.val)) with
  | none=>
    rw [left] at A
    cases right:b.find? (fun g=>decide (g.1=i.val)) with
    | none=>rw [right] at B;exact fun k=>(B k).trans (A k)
    | some v=>rw [right] at B;exact B
  | some v=>
    rw [left] at A
    have nonzero:slotCount i.val a≠0:=by
      intro z;have:= (none_iff a i.val).mpr z;rw [left] at this;contradiction
    have count:=once i
    rw [slotCount_append] at count
    have right:= (none_iff b i.val).mpr (by omega)
    rw [right] at B
    exact node_keep A B

theorem Captures.after {s t u:MachineState}{xs:Saved}(old:Captures s t xs)(keep:SameOpen t u):Captures s u xs:=by
  intro i
  have A:=old i
  dsimp only at A ⊢
  split at A <;>rename_i h <;>first|exact node_keep A (keep i)|exact fun k=>(keep i k).trans (A k)

theorem Captures.before {s t u:MachineState}{xs:Saved}(keep:SameOpen s t)(old:Captures t u xs):Captures s u xs:=by
  intro i
  have A:=old i
  dsimp only at A ⊢
  split at A <;>rename_i h <;>first|exact A|exact fun k=>(A k).trans (keep i k)

private theorem addrNat(i:Fin 49)(k:Fin 3):(cell i k).toNat=0x190000+24*i.val+8*k.val:=by
  have:=i.isLt;have:=k.isLt
  simp only [cell,Inner.openAddr,Inner.word,w,←BitVec.ofNat_add,BitVec.toNat_ofNat]
  omega

private theorem eq_cell (i j:Fin 49)(b k:Fin 3):cell i b=cell j k ↔ i=j ∧ b=k:=by
  constructor
  · intro h
    have v:=congrArg BitVec.toNat h;rw [addrNat,addrNat] at v
    have:=b.isLt;have:=k.isLt
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩;rfl

private theorem readPut (old:Word→Word)(i j:Fin 49)(k:Fin 3)(x:Nat):
    TreeChain.put (some (j,x)) old (cell i k)=(if i=j then piece x k else old (cell i k)):=by
  have zero:cell j 0=Inner.openAddr j.val:=by simp [cell,w]
  unfold TreeChain.put
  change (if cell i k=cell j 2 then _ else if cell i k=cell j 1 then _ else if cell i k=Inner.openAddr j.val then _ else _)=_
  rw [←zero];simp only [eq_cell]
  by_cases same:i=j <;>fin_cases k <;>simp [same,piece]

private theorem scratch_in (n:Fin 5)(guard:Bool)(z:Nat×Nat)(inside:z∈TreeChain.scratch n guard):
    0xdffea0-5*432≤z.1 ∧ z.2≤(TreeFrame.entrySp n).toNat:=by
  simp only [TreeChain.scratch,List.mem_cons,List.mem_nil_iff,or_false] at inside
  rcases inside with rfl|rfl <;>cases guard <;>revert n <;>decide +kernel

private theorem clear_open (n:Fin 5)(g:Bool)(i:Fin 49)(k:Fin 3):
    ∀z∈TreeChain.scratch n g,(cell i k).toNat<z.1 ∨ z.2≤(cell i k).toNat:=by
  intro z hz
  have floor:=(scratch_in n g z hz).1;rw [addrNat]
  have:=i.isLt;have:=k.isLt;left;omega

theorem captures_masked {s t:MachineState}{g:Bool}{n:Fin 5}{slot:Option (Fin 49)}{cut:Nat}
    (h:TreeChain.Masked g n s t (TreeChain.mkClip slot cut)):Captures s t (TreeChain.saves slot cut):=by
  cases slot with
  | none=>exact Captures.unchanged (fun i k=>h _ (clear_open n g i k))
  | some j=>
    intro i
    have words(k:Fin 3):t.getMem (cell i k)=if i=j then piece cut k else s.getMem (cell i k):=
      (h _ (clear_open n g i k)).trans (readPut _ _ _ _ _)
    by_cases same:j=i
    · subst i
      simpa [TreeChain.saves] using (node_iff.mpr (fun k=>by simpa using words k) : Inner.NodeMem t (Inner.openAddr j.val) cut)
    · have diff:j.val≠i.val:=fun e=>same (Fin.ext e)
      simpa [TreeChain.saves,diff] using (show ∀k,t.getMem (cell i k)=s.getMem (cell i k) from fun k=>by simpa [Ne.symm same] using words k)

theorem frame_masked {s t:MachineState}{g:Bool}{n:Fin 5}{clip:TreeChain.Clip}
    (h:TreeChain.Masked g n s t clip):MemEqOutside (writes n) s t:=by
  intro q hq
  have stack:=hq _ (by simp [writes] : (0xdffea0-5*432,(TreeFrame.entrySp n).toNat)∈writes n)
  have openings:=hq _ (by simp [writes] : (0x190000,0x190498)∈writes n)
  rw [h q (fun z hz=>by have lim:=scratch_in n g z hz;change q.toNat<0xdffea0-5*432 ∨ (TreeFrame.entrySp n).toNat≤q.toNat at stack;omega)]
  cases clip with
  | none=>rfl
  | some v=>
    obtain ⟨i,x⟩:=v
    have skip (k:Fin 3):q≠cell i k:=by
      rintro rfl;rw [addrNat] at openings;have:=i.isLt;have:=k.isLt;change _<0x190000 ∨ 0x190498≤_ at openings;omega
    have zero:cell i 0=Inner.openAddr i.val:=by simp [cell,w]
    change (if q=cell i 2 then _ else if q=cell i 1 then _ else if q=Inner.openAddr i.val then _ else _)=_
    rw [←zero,if_neg (skip 2),if_neg (skip 1),if_neg (skip 0)]

theorem captures_end {g:Bool}{n:Fin 5}{pos tag cap tap cut out len:Nat}{slot:Option (Fin 49)}{s t:MachineState}{c:ExecCost}
    (h:TreeChain.End g n pos tag cap tap slot s t out (TreeChain.mkClip slot cut) len c):
    Captures s t (TreeChain.saves slot cut) ∧ MemEqOutside (writes n) s t:=
  ⟨captures_masked h.stored,frame_masked h.stored⟩

#print axioms Captures.append
#print axioms captures_end
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeGuardIngress
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev changes:List Reg:=[.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x16,.x17,.x18,.x28,.x29,.x30,.x31]
private theorem sub_sum (a b:Word) : a-(a+b)=0#64-b := by
  rw [BitVec.sub_eq_iff_eq_add]
  rw [BitVec.add_comm a b, ←BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.zero_add]
theorem cursor (s:MachineState)(d:Decoded)(r:Fin 12)(n:Fin 5)(o:Fin 256)(i:Fin 16)(gs next:Array Nat)
 (env:Input s d r n o i)(rom:TreeInputs.Input s d r next gs)(owner:o.val<nOwners d r)(ix:i.val<2^rowDepth r)
 (on:guarded r=true)(fits:dig d r≤guardCap d.route r)(lf:d.leaves r<256):
 ∃t,Steps signImage s 42 45 t ∧ t.pc=TreeChain.before true 0 (guardCap d.route r) ∧
 TreeChain.Cursor true n (F5Caps2833.Address.flat d.position) (tag r o i) (guardCap d.route r) (tap d r) (slot d r o i) 0 (start r gs o i) t ∧
 t.getReg .x16=w (i.val*2^20) ∧ RegsPreserved changes s t ∧ ∀q,t.getMem q=s.getMem q:=by
 obtain ⟨a,A,ap,ac,ad,scaled,value,ar,am⟩:=prepare s d r n o i gs next env rom owner ix on fits
 have cap:=(cap_positive d.route r on)
 obtain ⟨b,B,res⟩:=TreeGuardSelect.run a r o i (d.leaves r) (guardCap d.route r) (dig d r) (rawSlot d r o) ap
  ((ar _ (by decide)).trans env.matchSlot) ((ar _ (by decide)).trans env.leaf) ((ar _ (by decide)).trans env.ix)
  ac ad scaled ((ar _ (by decide)).trans env.owner) ((ar _ (by decide)).trans env.row) cap.1 cap.2 fits lf i.isLt
 have regs:RegsPreserved changes s b:=ar.trans res.regs (by intro q;cases q <;>decide) (by intro q;cases q <;>decide)
 have mem(q:Word):b.getMem q=s.getMem q:=(res.mem q).trans (am q)
 have comp:guardCap d.route r-tap d r=dig d r:=by unfold tap;omega
 have wsub:w (tap d r)-w (guardCap d.route r)=0#64-w (dig d r):=by
   have e:tap d r+dig d r=guardCap d.route r:=by unfold tap;omega
   calc w (tap d r)-w (guardCap d.route r)=w (tap d r)-(w (tap d r)+w (dig d r)):=by rw [← BitVec.ofNat_add,e]
        _=0#64-w (dig d r):=sub_sum _ _
 have sel:b.getReg .x17=TreeChain.addrOf (slot d r o i):=by
  rw [res.selected]
  by_cases x:o.val=ownerAt d r <;>by_cases y:i.val=d.leaves r <;>
   simp [TreeChain.addrOf,slot,rawSlot,TreeTable.ownerMatch,x,y,eq_comm] <;>rfl
 have fix:TreeChain.Fixed true n (F5Caps2833.Address.flat d.position) (guardCap d.route r) (tap d r) (slot d r o i) b:=
  ⟨(regs _ (by decide)).trans env.sp,(regs _ (by decide)).trans env.ptr,(mem _).trans rom.data.position,res.radix,
   (regs _ (by decide)).trans env.coef,(regs _ (by decide)).trans env.mask,res.shift,res.adjust.trans wsub.symm,sel,
   (res.regs _ (by decide)).trans (ad.trans (congrArg w comp.symm))⟩
 obtain ⟨lo,mid,high⟩:=value
 have vc:TreeChain.valAt true b (start r gs o i):=⟨(res.regs _ (by decide)).trans lo,(res.regs _ (by decide)).trans mid,(res.regs _ (by decide)).trans high⟩
 exact ⟨b,A.trans B,by simpa only [TreeChain.before,TreeChain.atLoop,ite_true,if_neg (by omega:0≠guardCap d.route r)] using res.pc,
  ⟨fix,by simpa [TreeChain.countW,TreeChain.tick,TreeChain.w,TreeInputs.w,w,tap] using res.remaining,by simpa [TreeChain.tagR,TreeChain.w,TreeInputs.w,tag] using res.tag,vc⟩,
  (res.regs _ (by decide)).trans scaled,regs,mem⟩
#print axioms cursor
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeGuardIngress
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev OutsideFrame (n:Fin 5)(s t:MachineState):=∀a,TreeFrame.Outside n a → t.getMem a=s.getMem a

theorem frame_outside {n:Fin 5}{s t:MachineState}(f:OutsideFrame n s t):MemEqOutside (writes n) s t:=by
  intro a far
  have H:=far (0xdffea0-5*432,(TreeFrame.entrySp n).toNat) (by simp [writes])
  have B:0xdffea0-5*432≤(TreeFrame.frameSp n).toNat:=(show ∀j:Fin 5,0xdffea0-5*432≤(TreeFrame.frameSp j).toNat by decide) n
  apply f a
  change _ ∨ _
  rcases H with h|h
  · left;exact h.trans_le B
  · right;exact h

theorem open_outside {n:Fin 5}{s t:MachineState}(f:OutsideFrame n s t):SameOpen s t:=
  fun i k=>f _ ((show ∀(j:Fin 5)(i:Fin 49)(k:Fin 3),TreeFrame.Outside j (cell i k) by unfold TreeFrame.Outside;decide +kernel) n i k)

theorem setup_outside (n:Fin 5)(s:MachineState)(sp:s.getReg .x2=TreeFrame.frameSp n):OutsideFrame n s (TreeParent.setup s):=by
  intro a far
  apply TreeParent.unchanged n s sp a
  intro k hk eq
  have all:∀j:Fin 5,TreeParent.writes.all (fun k=>decide (¬((TreeFrame.cell j k).toNat<(TreeFrame.frameSp j).toNat ∨ (TreeFrame.entrySp j).toNat≤(TreeFrame.cell j k).toNat)))=true:=by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (all n) k hk) (eq ▸ far)

theorem slot_index {q:Reg}{k:Nat}(e:TreeFrame.slot q=some k):∃i:Fin 13,k=424-8*i.val:=by
  cases q <;> simp [TreeFrame.slot] at e <;> subst k <;> decide

theorem setup_spills {n:Fin 5}{s t:MachineState}(saved:TreeFrame.Saved n s t)(sp:t.getReg .x2=TreeFrame.frameSp n):
    TreeFrame.Saved n s (TreeParent.setup t):=by
  apply TreeFrame.saved_of_mem saved
  intro q k hk
  obtain ⟨i,rfl⟩:=slot_index hk
  apply TreeParent.unchanged n t sp
  have all:∀(j:Fin 5)(i:Fin 13),TreeParent.writes.all (fun k=>decide (TreeFrame.cell j (424-8*i.val)≠TreeFrame.cell j k))=true:=by decide +kernel
  exact fun k mem=>of_decide_eq_true (List.all_eq_true.mp (all n i) k mem)

abbrev farAt (a:Word)(rs:List (Nat×Nat)) := rs.all (fun p=>decide (a.toNat<p.1 ∨ p.2≤a.toNat))
abbrev fitsIn (a b:List (Nat×Nat)):=a.all (fun (p:Nat×Nat)=>b.any (fun q=>decide (q.1≤p.1 ∧ p.2≤q.2)))

theorem weaken {a b:List (Nat×Nat)} {s t:MachineState} (M:MemEqOutside a s t) (inside:fitsIn a b=true):MemEqOutside b s t:=by
  apply M.mono
  intro p out z hz
  obtain ⟨q,hq,ends⟩:=List.any_eq_true.mp (List.all_eq_true.mp inside z hz)
  have both:=of_decide_eq_true ends
  have other:=out q hq
  omega

theorem kept {rs:List (Nat×Nat)}{s t:MachineState}(M:MemEqOutside rs s t)(a:Word)(far:farAt a rs=true):t.getMem a=s.getMem a:=
  M a (fun z hz=>of_decide_eq_true (List.all_eq_true.mp far z hz))

abbrev outputOff (g:Bool):Nat:=if g then 200 else 96
theorem hash_frame (n:Fin 5)(g:Bool){s t:MachineState}(M:MemEqOutside (TreeHash.frame n (outputOff g)) s t):
    MemEqOutside (writes n) s t:=weaken M ((show ∀(j:Fin 5)(b:Bool),fitsIn (TreeHash.frame j (outputOff b)) (writes j)=true by decide +kernel) n g)

theorem hash_spills (n:Fin 5)(g:Bool){s t a:MachineState}(M:MemEqOutside (TreeHash.frame n (outputOff g)) s t)
    (saved:TreeFrame.Saved n a s):TreeFrame.Saved n a t:=by
  apply TreeFrame.saved_of_mem saved
  intro q k hk
  obtain ⟨i,rfl⟩:=slot_index hk
  exact kept M _ ((show ∀(j:Fin 5)(g:Bool)(i:Fin 13),farAt (TreeFrame.cell j (424-8*i.val)) (TreeHash.frame j (outputOff g))=true by decide +kernel) n g i)

theorem hash_open (n:Fin 5)(g:Bool){s t:MachineState}(M:MemEqOutside (TreeHash.frame n (outputOff g)) s t):SameOpen s t:=
  fun i k=>kept M _ ((show ∀(j:Fin 5)(b:Bool)(i:Fin 49)(k:Fin 3),farAt (cell i k) (TreeHash.frame j (outputOff b))=true by decide +kernel) n g i k)

theorem dest_match (n:Fin 5):TreeHash.w (TreeHash.dest n)=dest n:=by decide +revert +kernel
theorem frame_match (n:Fin 5):TreeHash.scratch n=TreeFrame.frameSp n:=by decide +revert +kernel
#print axioms hash_frame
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

abbrev pairIdeal (d:Decoded)(r:Fin 12)(owner h idx:Nat)(next guards:Array Nat):
    OracleComp HashSpec ((Nat×Saved)×(Nat×Saved)):=do
  let a←sideIdeal d r owner h idx next guards false
  let b←sideIdeal d r owner h idx next guards true
  return (a,b)
abbrev joined (out:(Nat×Saved)×(Nat×Saved)):=out.1.2++out.2.2
structure PairOutput (n:Fin 5)(d:Decoded)(r:Fin 12)(owner h idx:Nat)(s t:MachineState)
    (out:(Nat×Saved)×(Nat×Saved))(c:ExecCost):Prop where
  pc : t.pc=0x39f0#64
  controller : TreeParent.Controller d r n owner (h+1) idx (dest n) true t
  left : bankNode t n false out.1.1
  right : bankNode t n true out.2.1
  spills : ∀j k,TreeFrame.slot j=some k → t.getMem (TreeFrame.cell n k)=s.getMem (TreeFrame.cell n k)
  captures : Captures s t (joined out)
  bounded : ∀p∈joined out,p.2<2^113*36079
  counts : ∀slot,slotCount slot (joined out)=
    (if owner=ownerAt d r ∧idx=d.leaves r >>> (h+1) then activeSlots (offset r) (rowDepth r) (guarded r) (h+1) slot else 0)
  frame : MemEqOutside (writes n) s t
  cycles : c.cycles≤2*cyclesBound h+6600
  calls : c.calls=2*(treeFee d.route r h+levelCap d r h)
  blocks : c.blocks=2*(treeFee d.route r h+levelCap d r h)
  low : c.steps≤c.cycles

theorem pairRun {h:Nat}(side:SideRuns h)(raw:BitVec 256)(d:Decoded)(hit:decode raw=some d)(r:Fin 12)(n:Fin 5)
    (geo:n.val+(h+1)=rowDepth r)(owner idx:Nat)(ow:owner<nOwners d r)(ix:idx<2^(rowDepth r-(h+1)))
    (next guards:Array Nat)(s:MachineState)(mat:TreeInputs.Input s d r next guards)(pc:s.pc=0x38b8#64)
    (ctl:TreeParent.Controller d r n owner (h+1) idx (dest n) false s):
    SimRun signImage s (pairIdeal d r owner h idx next guards) (2*(stepsBound h+1850)) (PairOutput n d r owner h idx s):=by
  let fee:=stepsBound h+1850
  have P:=side raw d hit r n geo owner idx ow ix next guards s false mat pc ctl
  let after:=fun a:Nat×Saved=>(fun b:Nat×Saved=>(a,b)) <$> sideIdeal d r owner h idx next guards true
  have E:pairIdeal d r owner h idx next guards=(sideIdeal d r owner h idx next guards false >>= after):=by
    simp only [pairIdeal,after,map_eq_bind_pure_comp,Function.comp_def]
  rw [E]
  refine (P.bind (ideal₂:=after) (m₂:=fee) (P₂:=fun t a _ u out c=>out.1=a ∧ BranchResult n d r owner h idx true t u out.2 c) ?_).conseq (by dsimp only [fee];omega) ?_
  · intro t a c post _
    have P2:=side raw d hit r n geo owner idx ow ix next guards t true (mat.keep (TreeInputs.static_frame n post.frame)) post.pc post.controller
    apply (SimRun.map (fun b:Nat×Saved=>(a,b)) P2).conseq le_rfl
    rintro u out c ⟨b,B,rfl⟩ _
    exact ⟨rfl,B⟩
  · rintro u ⟨a,b⟩ c ⟨t,a0,c1,c2,A,_,⟨eq,B⟩,_,rfl⟩ _
    dsimp only at eq A B
    subst a0
    have left:bankNode u n false a.1:=by
      obtain ⟨l,m,k⟩:=A.bank
      have same:u.getMem (TreeFrame.childBank n false)=t.getMem (TreeFrame.childBank n false):=by simpa [leftCell,w] using B.leftKeep rfl 0
      exact ⟨same.trans l,
        (B.leftKeep rfl 1).trans m,(B.leftKeep rfl 2).trans k⟩
    have counts(slot:Nat):slotCount slot (a.2++b.2)=
        (if owner=ownerAt d r ∧idx=d.leaves r >>> (h+1) then activeSlots (offset r) (rowDepth r) (guarded r) (h+1) slot else 0):=by
      rw [slotCount_append,A.counts,B.counts];exact side_join_count d r owner h idx slot (by omega)
    have once (i:Fin 49):slotCount i.val (a.2++b.2)≤1:=by
      rw [counts];simp only [activeSlots];split <;> first | split <;> decide | decide
    refine ⟨B.pc,B.controller,left,B.bank,fun q k e=>(B.spills q k e).trans (A.spills q k e),
      A.captures.append B.captures once,?_,counts,A.frame.trans B.frame,?_,?_,?_,?_⟩
    · intro p hp;rcases List.mem_append.mp hp with x|x
      · exact A.bounded.2 p x
      · exact B.bounded.2 p x
    · have h1:=A.cycles;have h2:=B.cycles;change c1.cycles+c2.cycles≤_;omega
    · change c1.calls+c2.calls=_;rw [A.calls,B.calls];omega
    · change c1.blocks+c2.blocks=_;rw [A.blocks,B.blocks];omega
    · exact Nat.add_le_add A.low B.low
#print axioms pairRun
end
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Address
open OracleComp OracleSpec
set_option autoImplicit false
noncomputable section

abbrev mergeIdeal (d:Decoded)(r:Fin 12)(owner h idx:Nat)(p:(Nat×Saved)×(Nat×Saved)) :=
  (fun x=>(project false x,joined p)) <$> qQuery (nodeQuery (flat d.position) (16+levelTag r owner h+idx*2^23) p.1.1 p.2.1 false)

theorem forkIdeal (d:Decoded)(r:Fin 12)(owner h idx:Nat)(next guards:Array Nat):
    treeM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) d r owner next guards (h+1) idx =
    (pairIdeal d r owner h idx next guards >>= mergeIdeal d r owner h idx):=by
  rw [treeM]
  simp only [pairIdeal,sideIdeal,mergeIdeal,TreeParent.childIx,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,issued,
    wantSlot,openSlot,depthIndex,levelCap,levelTag,joined,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
#print axioms forkIdeal
end
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeCall
end

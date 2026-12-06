import ShrincsGolfCandidate.Caps2833.Forest.TreeTableData

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base TreeTable
open Forest.TreeBlocks.Block
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev beforeFlag (s:MachineState) := b38e8 (b38e4 (b38e0 (b38dc s)))
theorem readCells {d:Decoded} {j:Fin 12} {n:Fin 5} {owner h idx:Nat} {out:Word} {second:Bool} {s:MachineState}
    (R:Returned d j n owner h idx out second s) (D:BranchData s d j h) :
    let t:=beforeFlag s
    Steps signImage s 4 4 t ∧ t.pc=0x38ec#64 ∧ t.getReg .x17=w (capN d j (dt j h)) ∧
    t.getReg .x13=w (d.digits j (dt j h)) ∧ t.getReg .x2=TreeFrame.frameSp n ∧
    t.getReg .x9=w (childIx idx second) ∧ (∀a,t.getMem a=s.getMem a) :=by
  let a:=b38dc s
  have E0:=b38dc_steps s R.pc (by simp [Result.obligs,b38dcSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,R.fixed.sp] <;>fin_cases n <;>decide +kernel)
  have read:a.getReg .x10=capAddr d.route j+w (dt j h):=by
    change s.getMem (s.getReg .x2+72#64)=_;rw [R.fixed.sp];exact R.locals.cap
  have ad:a.getReg .x10+signExtend12 0#12=capAddr d.route j+w (dt j h):=by rw [read,show signExtend12 0#12=0#64 by rfl,BitVec.add_zero]
  let b:=b38e0 a
  have E1:=b38e0_steps a rfl (by rw [ad];exact (show ∀(r:Bool)(i:Fin 12)(k:Fin 5),accessValid (capAddr r i+w k.val) 1=true by decide +kernel) d.route j ⟨_,depthIndex j h⟩)
  have value:b.getReg .x17=w (capN d j (dt j h)):=by
    change (a.getByte (a.getReg .x10+signExtend12 0#12)).zeroExtend 64=_
    rw [ad];exact D.cap
  have sp:b.getReg .x2=TreeFrame.frameSp n:=R.fixed.sp
  let c:=b38e4 b
  have E2:=b38e4_steps b rfl (by simp [Result.obligs,b38e4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp] <;>fin_cases n <;>decide +kernel)
  have digit:c.getReg .x10=digitsAddr j+w (dt j h):=by
    change b.getMem (b.getReg .x2+64#64)=_;rw [sp];exact R.locals.digit
  have bd:c.getReg .x10+signExtend12 0#12=digitsAddr j+w (dt j h):=by rw [digit,show signExtend12 0#12=0#64 by rfl,BitVec.add_zero]
  have E3:=b38e8_steps c rfl (by rw [bd];exact (show ∀(i:Fin 12)(k:Fin 5),accessValid (digitsAddr i+w k.val) 1=true by decide +kernel) j ⟨_,depthIndex j h⟩)
  refine ⟨E0.trans (E1.trans (E2.trans E3)),rfl,value,?_,R.fixed.sp,R.index,fun _=>rfl⟩
  change (c.getByte (c.getReg .x10+signExtend12 0#12)).zeroExtend 64=_
  rw [bd];exact D.digit
#print axioms readCells
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base TreeTable
open Forest.TreeBlocks.Block
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev chooseCapture (d:Decoded) (j:Fin 12) (owner h idx:Nat) (second:Bool) :=
  ownerMatch d j owner && sibling (d.leaves j) h (childIx idx second)
abbrev markedPtr (d:Decoded) (j:Fin 12) (owner h idx:Nat) (second:Bool) : Word :=
  if chooseCapture d j owner h idx second then selPtr d j owner+captureStep j h else 0
structure ChainStart (d:Decoded) (j:Fin 12) (n:Fin 5) (owner h idx:Nat) (out:Word)
    (second:Bool) (lo mid hi:Word) (s:MachineState) : Prop where
  pc : s.pc=if capN d j (dt j h)=0 then 0x39d4#64 else 0x391c#64
  index : s.getReg .x9=w (childIx idx second)
  rowCopy : s.getReg .x20=w j
  writeTo : s.getReg .x8=TreeFrame.childBank n second
  flag : s.getReg .x24=if second then 0 else 1
  cap : s.getReg .x17=w (capN d j (dt j h))
  digit : s.getReg .x13=w (d.digits j (dt j h))
  capture : s.getReg .x14=markedPtr d j owner h idx second
  low : s.getReg .x11=lo
  middle : s.getReg .x12=mid
  high : s.getReg .x10=hi
  fixed : Fixed d j n owner h idx s
  locals : Locals d j n owner h idx out s

private theorem flagCalc (a:MachineState) : (b38ec a).getReg .x14=physicalFlag (a.getMem (a.getReg .x2+56#64)) (a.getReg .x9) :=by
  simp only [b38ec,Result.toState_getReg,b38ecSym.res,RegFile.get,E.eval,BinOp.eval,physicalFlag,BitVec.ofNat_eq_ofNat] <;>rfl
private theorem v38ec (n:Fin 5) (a:MachineState) (stk:a.getReg .x2=TreeFrame.frameSp n) : b38ecSym.res.obligs a :=by
  simp [Result.obligs,b38ecSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stk] <;>fin_cases n <;>decide +kernel
theorem reload {d:Decoded} {j:Fin 12} {n:Fin 5} {owner h:Nat} (idx:Fin 16) {out:Word} {second:Bool}
    {s:MachineState} {lo mid hi:Word} (R:Returned d j n owner h idx.val out second s) (D:BranchData s d j h)
    (lf:d.leaves j<256) (node:TreeFrame.Bank s (TreeFrame.cell n 128) lo mid hi) :
    Steps signImage s 16 16 (reloaded s) ∧ ChainStart d j n owner h idx.val out second lo mid hi (reloaded s) ∧
    ∀a,(reloaded s).getMem a=s.getMem a :=by
  obtain ⟨E0,P,cap,digit,sp,ix,mem⟩:=readCells R D
  let a:=beforeFlag s
  let b:=b38ec a
  have aSp:a.getReg .x2=TreeFrame.frameSp n:=sp
  have mx:∀x,a.getMem x=s.getMem x:=mem
  have ai:a.getReg .x9=w (childIx idx.val second):=ix
  have E1:=b38ec_steps a P (v38ec n a aSp)
  have path:a.getMem (a.getReg .x2+56#64)=w (d.leaves j >>> (h-1)):=by
    rw [aSp,mx];exact R.locals.siblingTest
  have tst:b.getReg .x14=flagWord (sibling (d.leaves j) h (childIx idx.val second)):=by
    apply (flagCalc a).trans
    rw [path,ai]
    have left:(d.leaves j >>> (h-1))<256:=(Nat.shiftRight_le _ _).trans_lt lf
    have right:childIx idx.val second<32:=(show ∀(i:Fin 16)(z:Bool),childIx i.val z<32 by decide +kernel) idx second
    exact flag_value ⟨_,left⟩ ⟨_,right⟩
  have bpc:b.pc=0x3900#64:=rfl
  have bSp:b.getReg .x2=TreeFrame.frameSp n:=R.fixed.sp
  obtain ⟨E2,pc,low,middle,high,ram⟩:=TreeFrame.loadChild n b bpc bSp
  have bcap:b.getReg .x17=w (capN d j (dt j h)):=cap
  have upper:capN d j (dt j h)<256:=caps_small d.route j ⟨_,depthIndex j h⟩
  have br:(b3900 b).pc=(if capN d j (dt j h)=0 then 0x39d4#64 else 0x391c#64):=by
    rw [pc,bcap]
    have z:w (capN d j (dt j h))=0 ↔ capN d j (dt j h)=0:= finite_eq _ 0 upper (by decide)
    simp only [z]
  have owned:b.getReg .x18=flagWord (ownerMatch d j owner):=R.fixed.capture
  have slot:b.getReg .x27=selPtr d j owner+captureStep j h:=R.fixed.outSlot
  have mask:(b3900 b).getReg .x14=markedPtr d j owner h idx.val second:=by
    change (0#64-(b.getReg .x18 &&& b.getReg .x14)) &&& b.getReg .x27=_
    rw [owned,tst,slot,mask_flag]
  have kg:=reload_regs s
  have ff:Fixed d j n owner h idx.val (reloaded s):=by
    apply R.fixed.keep
    intro q hq;exact kg q ((show ∀q∈fixedRegs,q∉loadRegs by decide) q hq)
  have ad8:TreeFrame.cell n 136=TreeFrame.cell n 128+8#64:=(show ∀k:Fin 5,TreeFrame.cell k 136=TreeFrame.cell k 128+8#64 by decide +kernel) n
  have ad16:TreeFrame.cell n 144=TreeFrame.cell n 128+16#64:=(show ∀k:Fin 5,TreeFrame.cell k 144=TreeFrame.cell k 128+16#64 by decide +kernel) n
  refine ⟨E0.trans (E1.trans E2),⟨br,(kg _ (by decide)).trans R.index,(kg _ (by decide)).trans R.rowCopy,
    (kg _ (by decide)).trans R.writeTo,(kg _ (by decide)).trans R.flag,bcap,digit,mask,low.trans node.low,?_,?_,ff,
    R.locals.keep (fun i=>reload_mem s _)⟩,reload_mem s⟩
  · rw [middle,ad8];exact node.middle
  · rw [high,ad16];exact node.high
#print axioms reload
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeParent
end

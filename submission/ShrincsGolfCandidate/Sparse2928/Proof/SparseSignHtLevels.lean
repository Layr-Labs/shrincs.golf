import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtAuthBounds
namespace ShrincsGolfCandidate.Sparse2928.SignHtLevels
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
def count (l:Fin 4) (n:Nat):=2^(htH l-n)
def cap (l:Fin 4) (n:Nat):=2^(htH l-(n+1))
def header (l:Fin 4) (n:Nat):=SignHtPairHash.tag l.val 0 n
def next (l:Fin 4) (n:Nat):Word:=if n=htH l then 0x271c else 0x2614
def source:=SignHtPairHash.source
def target:=SignHtPairHash.target
def stack:=pin SymState.init .x2 sp
shrincs_block restore := pathRun {} Images.signImage 0x25c4 4 0x25b4 stack
shrincs_block first8 := pathRun {} Images.signImage 0x2614 18 0x25c4 (pin stack .x25 8)
shrincs_block first9 := pathRun {} Images.signImage 0x2614 18 0x25c4 (pin stack .x25 9)
shrincs_block first10 := pathRun {} Images.signImage 0x2614 18 0x25c4 (pin stack .x25 10)
shrincs_block split := symRunAux {} (Images.signCode.drop 1432) 0x2660 4 SymState.init
shrincs_block indices := pathRun {} Images.signImage 0x2690 8 0x2670 SymState.init
shrincs_block cont := symRunAux {} (Images.signCode.drop 1409) 0x2604 4 SymState.init
shrincs_block jump := pathRun {} Images.signImage 0x2604 1 0x2718 SymState.init

structure Base (s:MachineState) (l:Fin 4) (tg:Fin 1024) (tree:Word):Prop where
  stack:s.getReg .x2=sp
  treeReg:s.getReg .x19=tree
  root:s.getReg .x22=0xffe0d8
  req:s.getReg .x24=0xffdc98
  ht:s.getReg .x25=W (htH l)
  one:s.getReg .x6=2
  step:s.getReg .x7=65536
  increase:s.getReg .x28=0x10000000
  readBase:s.getReg .x17=source 0
  writeBase:s.getReg .x16=target 0
  proof:s.getReg .x14=SignHtAuth.outputBase l
  index:s.getReg .x15=W tg.val
  matrix:s.getReg .x29=0xff7c98
  save:s.getMem 0xff7a50=SignTreeEntry.savedSlots l

structure Level (s:MachineState) (l:Fin 4) (tg:Fin 1024) (tree:Word) (n:Nat):Prop where
  pc:s.pc=next l n
  level:s.getReg .x13=W n
  header:s.getReg .x23=SignHtLevels.header l n
  width:s.getReg .x31=W (count l n)
  common:Base s l tg tree

structure Inner (s:MachineState) (l:Fin 4) (tg:Fin 1024) (tree:Word) (n j:Nat):Prop where
  pc:s.pc=(if j=cap l n then 0x2718 else 0x2690)
  level:s.getReg .x13=W n
  header:s.getReg .x23=SignHtLevels.header l n
  tag:s.getReg .x18=SignHtPairHash.tag l.val j n
  start:s.getReg .x8=source j
  dest:s.getReg .x9=target j
  width:s.getReg .x31=source (cap l n)
  half:s.getReg .x30=W (cap l n)
  common:Base s l tg tree

private theorem halfWord (l:Fin 4) (h:Fin 10) (hh:h.val<htH l):
    BinOp.eval (.w .sra) (W (count l h.val)+BinOp.eval (.w .srl) (W (count l h.val)) 31) 1=W (cap l h.val):=by
  revert l h;decide +kernel
private theorem activePC (l:Fin 4) (h:Fin 10) (hh:h.val<htH l) :
    (if BitVec.slt (W (count l h.val)) 2 then (0x2604:Word) else 0x2670)=0x2670:=by
  revert l h;decide +kernel
theorem enter (s:MachineState) (l:Fin 4) (tg:Fin 1024) (tree:Word) (h:Fin 10) (hh:h.val<htH l)
    (pc:s.pc=0x2660) (lvl:s.getReg .x13=W h.val) (head:s.getReg .x23=header l h.val)
    (width:s.getReg .x31=W (count l h.val)) (base:Base s l tg tree) :
    ∃ t,Steps Images.signImage s 12 12 t ∧ Inner t l tg tree h.val 0 ∧ ∀a:Word,t.getMem a=s.getMem a:=by
  let w:=split.res.toState s
  have c:=block_steps split (codeAt_drop Images.signImage 0x2660 1432 rfl (by decide)) trivial (init_entry s pc)
  have p:w.pc=0x2670:=by change (if BitVec.slt (s.getReg .x31) (s.getReg .x6) then (0x2604:Word) else 0x2670)=_;rw [width,base.one];exact activePC l h hh
  have half:w.getReg .x30=W (cap l h.val):=by change BinOp.eval (.w .sra) (s.getReg .x31+BinOp.eval (.w .srl) (s.getReg .x31) 31) 1=_;rw [width];exact halfWord l h hh
  have d:=path_steps indices (s:=w) trivial (init_entry w p)
  refine ⟨_,c.trans d,⟨?_,lvl,head,head,base.readBase,base.writeBase,?_,half,⟨base.stack,base.treeReg,base.root,base.req,base.ht,base.one,base.step,base.increase,base.readBase,base.writeBase,base.proof,base.index,base.matrix,base.save⟩⟩,fun _=>rfl⟩
  · have non:0≠cap l h.val:=by unfold cap;positivity
    rw [if_neg non];rfl
  · change w.getReg .x17+((((w.getReg .x30 <<< 32) >>> 26)-((w.getReg .x30 <<< 32) >>> 28)))=_
    rw [show w.getReg .x17=source 0 from base.readBase,half];clear * - l h;revert l h;decide +kernel

theorem finish (s:MachineState) (l:Fin 4) (tg:Fin 1024) (tree:Word) (h:Fin 10) (st:Inner s l tg tree h.val (cap l h.val)):
    ∃ t,Steps Images.signImage s 5 5 t ∧ Level t l tg tree (h.val+1) ∧ ∀a:Word,t.getMem a=s.getMem a:=by
  let u:=jump.res.toState s
  have first:=path_steps jump (s:=s) trivial (init_entry s (st.pc.trans (if_pos rfl)))
  have branch:=block_steps cont (codeAt_drop Images.signImage 0x2604 1409 rfl (by decide)) trivial (init_entry u (by rfl))
  refine ⟨_,first.trans branch,⟨?_,?_,?_,st.half,⟨st.common.stack,st.common.treeReg,st.common.root,st.common.req,st.common.ht,st.common.one,st.common.step,st.common.increase,st.common.readBase,st.common.writeBase,st.common.proof,st.common.index,st.common.matrix,st.common.save⟩⟩,fun _=>rfl⟩
  · change (if s.getReg .x13+1==s.getReg .x25 then (0x271c:Word) else 0x2614)=_
    rw [st.level,st.common.ht];clear * - l h;revert l h;decide +kernel
  · change s.getReg .x13+1=_;rw [st.level];clear * - h;revert h;decide +kernel
  · change s.getReg .x23+s.getReg .x28=_;rw [st.header,st.common.increase];clear * - l h;revert l h;decide +kernel
end ShrincsGolfCandidate.Sparse2928.SignHtLevels
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtLevels.enter
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtLevels.finish

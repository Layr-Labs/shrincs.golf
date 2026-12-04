import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenInit
namespace ShrincsGolfCandidate.Sparse2928.KeygenLevels
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

def count (l : Nat) := 2^(8-l)
def cap (l : Nat) := 2^(7-l)
def header (l : Nat) : Word := BitVec.ofNat 64 (12800+2^28*l)
def source (n : Nat) : Word := BitVec.ofNat 64 (0xff9d00+48*n)
def target (n : Nat) : Word := BitVec.ofNat 64 (0xff9cf8+24*n)
def next (l : Nat) : Word := if l=8 then 0x1678 else 0x1570
def stack:=pin SymState.init .x2 0xff99b0
shrincs_block restore := pathRun {} Images.keygenImage 0x1520 4 0x1510 stack
shrincs_block first := pathRun {} Images.keygenImage 0x1570 18 0x1520 (pin (pin stack .x25 8) .x9 20)
shrincs_block gate := pathRun {} Images.keygenImage 0x1574 1 0x1570 stack
shrincs_block active := pathRun {} Images.keygenImage 0x15bc 1 0x1574 (pin SymState.init .x10 0)
shrincs_block split := symRunAux {} (Images.keygenCode.drop 367) 0x15bc 4 SymState.init
shrincs_block indices := pathRun {} Images.keygenImage 0x15ec 8 0x15cc SymState.init
shrincs_block cont := symRunAux {} (Images.keygenCode.drop 344) 0x1560 4 SymState.init
shrincs_block jump := pathRun {} Images.keygenImage 0x1560 1 0x1674 SymState.init

structure Base (s : MachineState) : Prop where
  stack : s.getReg .x2=0xff99b0
  tree : s.getReg .x19=0
  root : s.getReg .x22=0xffff90
  req : s.getReg .x24=0xfffce8
  ht : s.getReg .x25=8
  one : s.getReg .x6=2
  step : s.getReg .x7=65536
  increase : s.getReg .x28=0x10000000
  readBase : s.getReg .x17=source 0
  writeBase : s.getReg .x16=target 0
  mem : KeygenInit.MerkleMem s

structure Level (s : MachineState) (l : Nat) : Prop where
  pc : s.pc=next l
  level : s.getReg .x13=BitVec.ofNat 64 l
  header : s.getReg .x23=KeygenLevels.header l
  width : s.getReg .x31=BitVec.ofNat 64 (count l)
  common : Base s

theorem beginTree (s : MachineState) (pc : s.pc=0x1510) (stk : s.getReg .x2=0xff99b0)
    (root : s.getReg .x24=0xfffce8) (tree : s.getReg .x19=0) (cnt : s.getReg .x9=20) (mem : KeygenInit.MerkleMem s) :
    ∃ t,Steps Images.keygenImage s 20 20 t ∧ Level t 0 ∧ ∀a:Word,t.getMem a=s.getMem a := by
  let u:=restore.res.toState s
  have rd:=path_steps restore (s:=s) trivial (pin_entry (init_entry s pc) stk)
  have more:=path_steps first (s:=u) trivial (pin_entry (pin_entry (pin_entry (init_entry u (by rfl)) (show u.getReg .x2=0xff99b0 from rfl))
    (show u.getReg .x25=8 from mem.ht)) (show u.getReg .x9=20 from cnt))
  refine ⟨_,rd.trans more,⟨rfl,rfl,?_,mem.number,⟨rfl,tree,mem.dest,root,rfl,rfl,rfl,rfl,rfl,rfl,⟨mem.dest,mem.target,mem.ht,mem.number,mem.select,mem.header,mem.treeReturn,mem.keyReturn,mem.publicOut⟩⟩⟩,fun _=>rfl⟩
  change s.getMem 0xff9a00+512=_;rw [mem.header];rfl

structure Inner (s : MachineState) (l j : Nat) : Prop where
  pc : s.pc=(if j=cap l then 0x1674 else 0x15ec)
  layer : s.getReg .x13=BitVec.ofNat 64 l
  header : s.getReg .x23=KeygenLevels.header l
  tag : s.getReg .x18=BitVec.ofNat 64 (12800+65536*j+2^28*l)
  start : s.getReg .x8=source j
  dest : s.getReg .x9=target j
  width : s.getReg .x31=source (cap l)
  half : s.getReg .x30=BitVec.ofNat 64 (cap l)
  common : Base s

private theorem halfWord (l : Fin 8) :
    BinOp.eval (.w .sra) (BitVec.ofNat 64 (count l.val) + BinOp.eval (.w .srl) (BitVec.ofNat 64 (count l.val)) 31) 1
    =BitVec.ofNat 64 (cap l.val) := by revert l;decide +kernel
private theorem activePC (l : Fin 8) :
    (if BitVec.slt (BitVec.ofNat 64 (count l.val)) 2 then (0x1560:Word) else 0x15cc)=0x15cc := by revert l;decide +kernel

theorem enter (s : MachineState) (l : Fin 8) (h : Level s l.val) :
    ∃ t,Steps Images.keygenImage s 14 14 t ∧ Inner t l.val 0 ∧ ∀a:Word,t.getMem a=s.getMem a := by
  have pc : s.pc=0x1570:=h.pc.trans (if_neg (Nat.ne_of_lt l.isLt))
  let u:=gate.res.toState s
  have a:=path_steps gate (s:=s) trivial (pin_entry (init_entry s pc) h.common.stack)
  have b:=path_steps active (s:=u) trivial (pin_entry (init_entry u (by rfl)) (show u.getReg .x10=0 from h.common.mem.select))
  let v:=active.res.toState u
  have c:=block_steps split (codeAt_drop Images.keygenImage 0x15bc 367 rfl (by decide)) trivial (init_entry v (by rfl))
  let w:=split.res.toState v
  have p : w.pc=0x15cc := by
    change (if BitVec.slt (s.getReg .x31) (s.getReg .x6) then (0x1560:Word) else 0x15cc)=_
    rw [h.width,h.common.one];exact activePC l
  have half : w.getReg .x30=BitVec.ofNat 64 (cap l.val) := by
    change BinOp.eval (.w .sra) (s.getReg .x31+BinOp.eval (.w .srl) (s.getReg .x31) 31) 1=_
    rw [h.width];exact halfWord l
  have d:=path_steps indices (s:=w) trivial (init_entry w p)
  refine ⟨_,((a.trans b).trans c).trans d,⟨?_,h.level,h.header,h.header,h.common.readBase,
    h.common.writeBase,?_,half,⟨rfl,h.common.tree,h.common.root,h.common.req,h.common.ht,h.common.one,h.common.step,h.common.increase,
    h.common.readBase,h.common.writeBase,⟨h.common.mem.dest,h.common.mem.target,h.common.mem.ht,h.common.mem.number,h.common.mem.select,h.common.mem.header,h.common.mem.treeReturn,h.common.mem.keyReturn,h.common.mem.publicOut⟩⟩⟩,fun _=>rfl⟩
  · have non : 0≠cap l.val := by unfold cap;positivity
    rw [if_neg non];rfl
  · change w.getReg .x17+((((w.getReg .x30 <<< 32) >>> 26)-((w.getReg .x30 <<< 32) >>> 28)))=_
    rw [show w.getReg .x17=source 0 from h.common.readBase,half];clear * - l;revert l;decide +kernel

theorem finish (s : MachineState) (l : Fin 8) (h : Inner s l.val (cap l.val)) :
    ∃ t,Steps Images.keygenImage s 5 5 t ∧ Level t (l.val+1) ∧ ∀a:Word,t.getMem a=s.getMem a := by
  let u:=jump.res.toState s
  have first:=path_steps jump (s:=s) trivial (init_entry s (h.pc.trans (if_pos rfl)))
  have branch:=block_steps cont (codeAt_drop Images.keygenImage 0x1560 344 rfl (by decide)) trivial (init_entry u (by rfl))
  refine ⟨_,first.trans branch,⟨?_,?_,?_,?_,⟨h.common.stack,h.common.tree,h.common.root,h.common.req,h.common.ht,h.common.one,h.common.step,h.common.increase,h.common.readBase,h.common.writeBase,⟨h.common.mem.dest,h.common.mem.target,h.common.mem.ht,h.common.mem.number,h.common.mem.select,h.common.mem.header,h.common.mem.treeReturn,h.common.mem.keyReturn,h.common.mem.publicOut⟩⟩⟩,fun _=>rfl⟩
  · change (if s.getReg .x13+1==s.getReg .x25 then (0x1678:Word) else 0x1570)=_
    rw [h.layer,h.common.ht];clear * - l;revert l;decide +kernel
  · change s.getReg .x13+1=_;rw [h.layer];clear * - l;revert l;decide +kernel
  · change s.getReg .x23+s.getReg .x28=_;rw [h.header,h.common.increase];clear * - l;revert l;decide +kernel
  · exact h.half.trans (by clear * - l;revert l;decide +kernel)
end ShrincsGolfCandidate.Sparse2928.KeygenLevels
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenLevels.beginTree
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenLevels.enter
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenLevels.finish

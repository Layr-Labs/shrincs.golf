import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardCap
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardNodes
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRowStart
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDecodePutBlocks
namespace ShrincsGolfCandidate.Sparse2928.SignGuardRoute
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignGuardClimb
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
def layout:=pin (pin SymState.init .x2 sp) .x1 0xffe178
shrincs_block prep:=pathRun {} Images.signImage 0x1d6c 18 0x1d10 layout
def index (r:Fin 11) (l:Fin 4):Fin 180:=⟨VerifyForestRows.baseSlot r.val+l.val,by revert r l;decide +kernel⟩
def upper (r:Fin 11):Nat:=VerifyForestRows.depth r.val-1
def shifted (r:Fin 11) (l:Fin 4) (edge:Fin 16):Fin 16:=
  ⟨edge.val/2^(upper r-l.val),by exact lt_of_le_of_lt (Nat.div_le_self ..) edge.isLt⟩
def cap (r:Fin 11) (l:Fin 4):Fin 12:=⟨SignGuardCap.size r.val l.val,by revert r l;decide +kernel⟩
def n (l:Fin 4):Fin 17:=⟨2*2^l.val,by revert l;decide +kernel⟩
def digitPtr (r:Fin 11) (l:Fin 4):Word:=SignDecodePut.slot r.val l.val
def basePtr (r:Fin 11):Word:=W (SignDecodePut.outBase r.val)

private theorem edgeAt (r:Fin 11) (l:Fin 4) (e:Fin 16) (valid:l.val≤upper r):
    BinOp.eval (.w .sra) (W e.val) (BinOp.eval (.w .sub) (W (upper r)) (W l.val))=W (shifted r l e).val:=by
  revert r l e;decide +kernel
private theorem digitAt (r:Fin 11) (l:Fin 4):basePtr r+(W l.val <<< (2:Nat))=digitPtr r l:=by revert r l;decide +kernel
private theorem tagAt (r:Fin 11) (l:Fin 4):VerifyForestChain.base r.val 0 0 0+(W l.val <<< (28:Nat))=VerifyForestChain.base r.val 0 l.val 0:=by revert r l;decide +kernel
private theorem slotAt (r:Fin 11) (l:Fin 4):
    let v:Word := (W (VerifyForestRows.baseSlot r.val)+W l.val) <<< (32:Nat)
    ((v >>> (27:Nat))-(v >>> (29:Nat)))+0xffe178=lane (index r l) 0:=by revert r l;decide +kernel

structure Setup (s:MachineState) (row:Fin 11) (l:Fin 4) (edge:Fin 16) (digit:Fin 12) (addr own selected:Word):Prop where
  pc:s.pc=0x1d10
  stack:s.getReg .x2=sp
  baseSig:s.getReg .x1=0xffe178
  buf:s.getReg .x22=0xffdc98
  pad:s.getReg .x21=0xffdcd8
  one:s.getReg .x24=0x200000000
  table:s.getReg .x25=0xffab18
  level:s.getReg .x14=W l.val
  edge:s.getReg .x10=W edge.val
  length:s.getReg .x15=W (cap row l).val
  width:s.getReg .x16=W (n l).val
  address:s.getReg .x9=addr
  owner:s.getReg .x18=own
  chosen:s.getReg .x19=selected
  high:s.getMem 0xffaa48=W (upper row)
  digits:s.getMem 0xffaa40=basePtr row
  rowStart:s.getMem 0xffaa30=W (VerifyForestRows.baseSlot row.val)
  tag:s.getMem 0xffaa38=VerifyForestChain.base row.val 0 0 0
  digit:s.getWord32 (digitPtr row l)=(W digit.val).truncate 32
def keep (r:Reg):Bool:= !([Reg.x6,.x7,.x10,.x11,.x17,.x28,.x29].contains r)
theorem run (s:MachineState) (row:Fin 11) (l:Fin 4) (edge:Fin 16) (digit:Fin 12) (addr own selected:Word)
    (valid:l.val≤upper row) (h:Setup s row l edge digit addr own selected):
    ∃ t,Steps Images.signImage s 18 18 t ∧ t.pc=0x1d6c ∧ t.getReg .x17=0 ∧ t.mem=s.mem ∧
      (∀ r:Reg,keep r=true→t.getReg r=s.getReg r) ∧ SignGuardNodes.Config t (index row l) row (shifted row l edge) l
        (cap row l) digit (n l) addr own selected (digitPtr row l):=by
  let t:=prep.res.toState s
  have tr:=path_steps prep (s:=s) trivial (pin_entry (pin_entry (init_entry s h.pc) h.stack) h.baseSig)
  refine ⟨t,tr,rfl,rfl,rfl,?_,⟨rfl,h.buf,h.pad,h.one,h.table,?_,?_,?_,h.digit,?_,h.address,h.length,h.width,?_,h.owner,h.chosen⟩⟩
  · intro r hr;cases r <;> first | cases (show false=true from hr) | exact h.stack.symm | exact h.baseSig.symm | rfl
  · change BinOp.eval (.w .sra) (s.getReg .x10) (BinOp.eval (.w .sub) (s.getMem 0xffaa48) (s.getReg .x14))=_
    rw [h.edge,h.high,h.level,edgeAt _ _ _ valid]
  · change s.getMem 0xffaa40+(s.getReg .x14 <<< 2)=_
    rw [h.digits,h.level,digitAt]
  · exact (by decide +kernel : ∀ r:Fin 11,∀ m:Fin 4,accessValid (SignDecodePut.slot r.val m.val) 4=true) row l
  · change s.getMem 0xffaa38+(s.getReg .x14 <<< 28)=_;rw [h.tag,h.level,tagAt]
  · let v:Word := (s.getMem 0xffaa30+s.getReg .x14) <<< (32:Nat)
    change ((v >>> (27:Nat))-(v >>> (29:Nat)))+0xffe178=_
    dsimp only [v]
    rw [h.rowStart,h.level];exact slotAt row l
end ShrincsGolfCandidate.Sparse2928.SignGuardRoute
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardRoute.run

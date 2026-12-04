import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLevels
namespace ShrincsGolfCandidate.Sparse2928.SignHtLevels
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
structure Saved (s:MachineState) (l:Fin 4) (tg:Fin 1024):Prop where
  dest:s.getMem 0xff7988=0xffe0d8
  target:s.getMem 0xff7980=W tg.val
  height:s.getMem 0xff7978=W (htH l)
  count:s.getMem 0xff7970=W (htN l)
  slots:s.getMem 0xff7a50=SignTreeEntry.savedSlots l
  tag:s.getMem 0xff79b0=W (4096*l.val)

theorem beginTree (s:MachineState) (l:Fin 4) (tg:Fin 1024) (tree:Word) (pc:s.pc=0x25d4)
    (stk:s.getReg .x2=sp) (req:s.getReg .x24=0xffdc98) (tr:s.getReg .x19=tree)
    (digits:s.getReg .x9=W (htL l)) (m:Saved s l tg):
    ∃ t,Steps Images.signImage s 20 20 t ∧ Level t l tg tree 0 ∧ ∀a:Word,t.getMem a=s.getMem a:=by
  let u:=restore.res.toState s
  have get:=path_steps restore (s:=s) trivial (pin_entry (init_entry s pc) stk)
  have top:u.getReg .x25=W (htH l):=m.height
  have us:u.getReg .x2=sp:=by rfl
  have up:u.pc=0x25e4:=by rfl
  have dest:u.getReg .x22=0xffe0d8:=m.dest
  have targetWord:u.getReg .x15=W tg.val:=m.target
  have size:u.getReg .x31=W (count l 0):=m.count.trans (by clear * - l;revert l;decide +kernel)
  fin_cases l <;> first
    | have path:=path_steps first9 (s:=u) trivial (pin_entry (pin_entry (init_entry u up) us) top)
    | have path:=path_steps first10 (s:=u) trivial (pin_entry (pin_entry (init_entry u up) us) top)
    | have path:=path_steps first8 (s:=u) trivial (pin_entry (pin_entry (init_entry u up) us) top)
  all_goals
    refine ⟨_,get.trans path,⟨rfl,rfl,?_,size,⟨rfl,tr,dest,req,rfl,rfl,rfl,rfl,rfl,rfl,?_,targetWord,rfl,m.slots⟩⟩,fun _=>rfl⟩
    · change s.getMem 0xff79b0+512=_;rw [m.tag];rfl
    · change s.getMem 0xff7a50+((s.getReg .x9 <<< 5)-(s.getReg .x9 <<< 3))=_
      rw [m.slots,digits];rfl
end ShrincsGolfCandidate.Sparse2928.SignHtLevels
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtLevels.beginTree

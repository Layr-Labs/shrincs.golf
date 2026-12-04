import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtConfigBase
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtConfigBlocks0
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtConfigBlocks1
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtConfigBlocks2
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtConfigBlocks3
namespace ShrincsGolfCandidate.Sparse2928.SignHtActivate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
def cfg (l:Fin 4):Result:=match l.val with | 0=>cfg0_8.res | 1=>cfg1_8.res | 2=>cfg2_8.res | _=>cfg3_8.res
theorem config_steps (t:MachineState) (l:Fin 4) (stack:t.getReg .x2=sp) (ctr:t.getReg .x9=W (htL l)) (layer:t.getReg .x13=W l.val)
    (root:t.getReg .x22=0xffe0d8) (width:t.getReg .x23=W (htW l)) (buf:t.getReg .x24=0xffdc98) (height:t.getReg .x25=W (htH l))
    (ds:t.getReg .x27=W (htL l)) (pc:t.pc=0x2190):Steps Images.signImage t 76 76 ((cfg l).toState t):=by
  fin_cases l
  · exact split0 t (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (init_entry t pc) stack) ctr) layer) root) width) buf) height) ds)
  · exact split1 t (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (init_entry t pc) stack) ctr) layer) root) width) buf) height) ds)
  · exact split2 t (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (init_entry t pc) stack) ctr) layer) root) width) buf) height) ds)
  · exact split3 t (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (init_entry t pc) stack) ctr) layer) root) width) buf) height) ds)
structure PreConfig (s u:MachineState) (sk:SecretKey) (l:Fin 4) (tg:Fin 1024) (tree:Word) (ds:Fin (htL l)→Fin 71):Prop where
  stack:u.getReg .x2=sp
  count:u.getReg .x9=W (htL l)
  layer:u.getReg .x13=W l.val
  leaf:u.getReg .x15=W tg.val
  treeReg:u.getReg .x19=tree
  root:u.getReg .x22=0xffe0d8
  width:u.getReg .x23=W (htW l)
  buf:u.getReg .x24=0xffdc98
  height:u.getReg .x25=W (htH l)
  digits:u.getReg .x27=W (htL l)
  save:u.getMem 0xff7a50=SignTreeEntry.savedSlots l
  input:u.getMem 0xff79f8=0xffdf18
  secret:u.getMem 0xff7a48=16
  sk0:u.getMem 16=(Frames.seed sk).1
  sk1:u.getMem 24=(Frames.seed sk).2
  words(j:Fin (htL l)):u.getWord32 (SignHtSeedChoice.loc j.val)=(W (ds j).val).truncate 32
  spill:SignHtReturn.Saved u s
  mem(a:Word):frame a→u.getMem a=s.getMem a

theorem cfgFrame (l:Fin 4) (s:MachineState) (a:Word) (outside:a.toNat<0xff7960 ∨ 0xff7a48≤a.toNat):
    ((cfg l).toState s).getMem a=s.getMem a:=by
  fin_cases l <;> apply result_frame_outside_constants _ s 0xff7960 0xff7a48 a outside <;> decide +kernel

theorem configured (s u:MachineState) (sk:SecretKey) (l:Fin 4) (tg:Fin 1024) (tree:Word) (ds:Fin (htL l)→Fin 71)
    (h:PreConfig s u sk l tg tree ds) (pc:u.pc=0x2190):
    ∃ t,Steps Images.signImage u 76 76 t ∧ Initialized s t sk l tg tree ds:=by
  let t:=(cfg l).toState u
  have run:=config_steps u l h.stack h.count h.layer h.root h.width h.buf h.height h.digits pc
  have c (a:Word) (out:a.toNat<0xff7960 ∨ 0xff7a48≤a.toNat):t.getMem a=u.getMem a:=cfgFrame l u a out
  have after(j:Fin 22):0xff7a48≤(alignToDword (SignHtSeedChoice.loc j.val)).toNat:=by clear * - j;revert j;decide +kernel
  have digits(j:Fin (htL l)):t.getWord32 (SignHtSeedChoice.loc j.val)=(W (ds j).val).truncate 32:=
    (congrArg (fun w:Word=>extractWord32 w (byteOffset (SignHtSeedChoice.loc j.val)/4)) (c _ (Or.inr (after (SignHtEnds.asDigit j))))).trans (h.words j)
  have spill:SignHtReturn.Saved t s:=by
    intro i;apply (c _ (Or.inr ?_)).trans (h.spill i);clear * - i;revert i;decide +kernel
  have mem(a:Word)(ok:frame a):t.getMem a=s.getMem a:=(c a (by unfold frame at ok;omega)).trans (h.mem a ok)
  refine ⟨t,run,?_,?_,?_,?_,?_,spill,mem⟩
  · have mask:(BinOp.eval .sltu (u.getMem 0xff7a50) 1)+0xffffffffffffffff=(-1):=by rw [h.save];clear * - l;revert l;decide +kernel
    have enable:BinOp.eval .sltu 0 (u.getMem 0xff7a50)=1:=by rw [h.save];clear * - l;revert l;decide +kernel
    have target:((u.getReg .x15 <<< (32:Nat)) >>> (32:Nat))=W tg.val:=by rw [h.leaf];clear * - tg;revert tg;decide +kernel
    have shift(n:Nat):u.getReg .x19 >>> n=tree >>> n:=congrArg (fun w:Word=>w >>> n) h.treeReg
    fin_cases l <;> refine ⟨rfl,rfl,h.treeReg,rfl,rfl,rfl,rfl,rfl,rfl,enable,target,rfl,?_,h.secret,h.sk0,h.sk1,mask,h.save,h.input,digits,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    all_goals
      intro j;fin_cases j
      · exact shift 8
      · exact shift 16
      · exact shift 24
      · exact shift 32
      · exact shift 40
      · exact shift 48
      · exact shift 56
  · fin_cases l <;> rfl
  · fin_cases l <;> rfl
  · fin_cases l <;> rfl
  · fin_cases l <;> exact ⟨rfl,h.leaf,rfl,rfl,h.save,rfl⟩
end ShrincsGolfCandidate.Sparse2928.SignHtActivate
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtActivate.configured

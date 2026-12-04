import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerNumbers
namespace ShrincsGolfCandidate.Sparse2928.SignController
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

structure BodyRegs (s:MachineState) (l:Fin 4):Prop where
  layer:s.getReg .x21=W l.val
  cursor:s.getReg .x24=W (SignTreeEntry.cursor l)
  len:s.getReg .x8=W (htL l)
  height:s.getReg .x22=W (htH l)
  layerTable:s.getReg .x23=0xfffe18
  widthTable:s.getReg .x26=0xfffe58

def lookup (l:Fin 4):=pin (pin (pin (pin SymState.init .x2 0xffdee0) .x21 (W l.val)) .x23 0xfffe18) .x26 0xfffe58
def load (l:Fin 4):=pin SymState.init .x18 (SignWotsCall.addr l)
def cal (l:Fin 4):=pin (pin (pin (pin (pin SymState.init .x14 0) .x21 (W l.val)) .x22 (W (htH l))) .x25 1) .x27 (W (htCtrBits l))
shrincs_block entry0:=pathRun {} Images.signImage 0x29f8 9 0x29d4 (lookup 0)
shrincs_block ctr0:=pathRun {} Images.signImage 0x29fc 1 0x29f8 (load 0)
shrincs_block init0:=pathRun {} Images.signImage 0x2a18 7 0x29fc (cal 0)
shrincs_block entry1:=pathRun {} Images.signImage 0x29f8 9 0x29d4 (lookup 1)
shrincs_block ctr1:=pathRun {} Images.signImage 0x29fc 1 0x29f8 (load 1)
shrincs_block init1:=pathRun {} Images.signImage 0x2a18 7 0x29fc (cal 1)
shrincs_block entry2:=pathRun {} Images.signImage 0x29f8 9 0x29d4 (lookup 2)
shrincs_block ctr2:=pathRun {} Images.signImage 0x29fc 1 0x29f8 (load 2)
shrincs_block init2:=pathRun {} Images.signImage 0x2a18 7 0x29fc (cal 2)
shrincs_block entry3:=pathRun {} Images.signImage 0x29f8 9 0x29d4 (lookup 3)
shrincs_block ctr3:=pathRun {} Images.signImage 0x29fc 1 0x29f8 (load 3)
shrincs_block init3:=pathRun {} Images.signImage 0x2a18 7 0x29fc (cal 3)
def countLoc (l:Fin 4):Word:=W (0xfffe58+4*l.val)
theorem bits (s:MachineState)(data:SignDecodeData.Present s)(l:Fin 4):
    ((s.getWord32 (countLoc l)).setWidth 64)=W (htCtrBits l):=by
  have eq:s.getWord32 (countLoc l)=SignDecodeData.embedded.getWord32 (countLoc l):=by
    unfold MachineState.getWord32;rw [data _ (by clear * - l;revert l;decide +kernel)]
  rw [eq];clear * - l;revert l;decide +kernel

structure Ready (s t:MachineState) (l:Fin 4) (p:Position):Prop where
  pc:t.pc=0x2a18
  reg:SignWotsCall.Registers t l (coord p l) (address p l)
  same:BodyRegs t l
  ctr:t.getReg .x14=0
  mem:t.mem=s.mem

private theorem head0 (s:MachineState)(p:Position)(h:Header s p 0)(zero:SignWotsCall.ctr s 0 0)
    (data:SignDecodeData.Present s)(base:s.getMem 0xffdef0=0xfff25c):∃ t k,Steps Images.signImage s 17 k t ∧ k≤100 ∧ Ready s t 0 p:=by
  let u:=entry0.res.toState s
  have a:=path_steps entry0 (s:=s) trivial (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s h.pc) h.sp) h.layer) h.layerTable) h.widths)
  have geom:s.getMem 0xfffe18=SignHtActivate.geom 0:=SignHtActivate.g s data 0
  have limit:u.getReg .x27=W (htCtrBits 0):=bits s data 0
  have ht:u.getReg .x22=W (htH 0):=by change LoadKind.w.fromWord (s.getMem 0xfffe18) 0=_;rw [geom];rfl
  have len:u.getReg .x8=W (htL 0):=by change LoadKind.w.fromWord (s.getMem 0xfffe18) 4=_;rw [geom];rfl
  have off:u.getReg .x18=SignWotsCall.addr 0:=by exact base
  let v:=ctr0.res.toState u
  have b:=path_steps ctr0 (s:=u) trivial (pin_entry (init_entry u (by rfl)) off)
  have z:v.getReg .x14=0:=congrArg (fun x:BitVec 32=>x.signExtend 64) zero
  have c:=path_steps init0 (s:=v) trivial (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (init_entry v (by rfl)) z) (show v.getReg .x21=W 0 from rfl)) ht) h.one) limit)
  refine ⟨_,_,(a.trans b).trans c,by decide +kernel,rfl,⟨rfl,?_,rfl,?_,rfl,rfl,rfl⟩,⟨rfl,h.cursor,len,rfl,rfl,rfl⟩,rfl,rfl⟩
  · change (s.getReg .x9 >>> (9:Nat))=_;rw [h.position];exact shift p 0
  · change BinOp.eval (.w .add) (rv64_remu (s.getReg .x9) (W 512)) 0=_
    rw [h.position];change BinOp.eval (.w .add) (rv64_remu (W (layerPosition p 0)) (W (2^htH 0))) 0=_;rw [residue p 0];exact norm _ (lt_of_lt_of_le (coord_small p 0) (SignHtResult.physical 0).2.1)
private theorem head1 (s:MachineState)(p:Position)(h:Header s p 1)(zero:SignWotsCall.ctr s 1 0)
    (data:SignDecodeData.Present s)(base:s.getMem 0xffdef0=0xfff25c):∃ t k,Steps Images.signImage s 17 k t ∧ k≤100 ∧ Ready s t 1 p:=by
  let u:=entry1.res.toState s
  have a:=path_steps entry1 (s:=s) trivial (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s h.pc) h.sp) h.layer) h.layerTable) h.widths)
  have geom:s.getMem 0xfffe28=SignHtActivate.geom 1:=SignHtActivate.g s data 1
  have limit:u.getReg .x27=W (htCtrBits 1):=bits s data 1
  have ht:u.getReg .x22=W (htH 1):=by change LoadKind.w.fromWord (s.getMem 0xfffe28) 0=_;rw [geom];rfl
  have len:u.getReg .x8=W (htL 1):=by change LoadKind.w.fromWord (s.getMem 0xfffe28) 4=_;rw [geom];rfl
  have off:u.getReg .x18=SignWotsCall.addr 1:=by change s.getMem 0xffdef0+4=_;rw [base];rfl
  let v:=ctr1.res.toState u
  have b:=path_steps ctr1 (s:=u) trivial (pin_entry (init_entry u (by rfl)) off)
  have z:v.getReg .x14=0:=congrArg (fun x:BitVec 32=>x.signExtend 64) zero
  have c:=path_steps init1 (s:=v) trivial (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (init_entry v (by rfl)) z) (show v.getReg .x21=W 1 from rfl)) ht) h.one) limit)
  refine ⟨_,_,(a.trans b).trans c,by decide +kernel,rfl,⟨rfl,?_,rfl,?_,rfl,rfl,rfl⟩,⟨rfl,h.cursor,len,rfl,rfl,rfl⟩,rfl,rfl⟩
  · change (s.getReg .x9 >>> (9:Nat))=_;rw [h.position];exact shift p 1
  · change BinOp.eval (.w .add) (rv64_remu (s.getReg .x9) (W 512)) 0=_
    rw [h.position];change BinOp.eval (.w .add) (rv64_remu (W (layerPosition p 1)) (W (2^htH 1))) 0=_;rw [residue p 1];exact norm _ (lt_of_lt_of_le (coord_small p 1) (SignHtResult.physical 1).2.1)
private theorem head2 (s:MachineState)(p:Position)(h:Header s p 2)(zero:SignWotsCall.ctr s 2 0)
    (data:SignDecodeData.Present s)(base:s.getMem 0xffdef0=0xfff25c):∃ t k,Steps Images.signImage s 17 k t ∧ k≤100 ∧ Ready s t 2 p:=by
  let u:=entry2.res.toState s
  have a:=path_steps entry2 (s:=s) trivial (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s h.pc) h.sp) h.layer) h.layerTable) h.widths)
  have geom:s.getMem 0xfffe38=SignHtActivate.geom 2:=SignHtActivate.g s data 2
  have limit:u.getReg .x27=W (htCtrBits 2):=bits s data 2
  have ht:u.getReg .x22=W (htH 2):=by change LoadKind.w.fromWord (s.getMem 0xfffe38) 0=_;rw [geom];rfl
  have len:u.getReg .x8=W (htL 2):=by change LoadKind.w.fromWord (s.getMem 0xfffe38) 4=_;rw [geom];rfl
  have off:u.getReg .x18=SignWotsCall.addr 2:=by change s.getMem 0xffdef0+8=_;rw [base];rfl
  let v:=ctr2.res.toState u
  have b:=path_steps ctr2 (s:=u) trivial (pin_entry (init_entry u (by rfl)) off)
  have z:v.getReg .x14=0:=congrArg (fun x:BitVec 32=>x.signExtend 64) zero
  have c:=path_steps init2 (s:=v) trivial (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (init_entry v (by rfl)) z) (show v.getReg .x21=W 2 from rfl)) ht) h.one) limit)
  refine ⟨_,_,(a.trans b).trans c,by decide +kernel,rfl,⟨rfl,?_,rfl,?_,rfl,rfl,rfl⟩,⟨rfl,h.cursor,len,rfl,rfl,rfl⟩,rfl,rfl⟩
  · change (s.getReg .x9 >>> (10:Nat))=_;rw [h.position];exact shift p 2
  · change BinOp.eval (.w .add) (rv64_remu (s.getReg .x9) (W 1024)) 0=_
    rw [h.position];change BinOp.eval (.w .add) (rv64_remu (W (layerPosition p 2)) (W (2^htH 2))) 0=_;rw [residue p 2];exact norm _ (lt_of_lt_of_le (coord_small p 2) (SignHtResult.physical 2).2.1)
private theorem head3 (s:MachineState)(p:Position)(h:Header s p 3)(zero:SignWotsCall.ctr s 3 0)
    (data:SignDecodeData.Present s)(base:s.getMem 0xffdef0=0xfff25c):∃ t k,Steps Images.signImage s 17 k t ∧ k≤100 ∧ Ready s t 3 p:=by
  let u:=entry3.res.toState s
  have a:=path_steps entry3 (s:=s) trivial (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s h.pc) h.sp) h.layer) h.layerTable) h.widths)
  have geom:s.getMem 0xfffe48=SignHtActivate.geom 3:=SignHtActivate.g s data 3
  have limit:u.getReg .x27=W (htCtrBits 3):=bits s data 3
  have ht:u.getReg .x22=W (htH 3):=by change LoadKind.w.fromWord (s.getMem 0xfffe48) 0=_;rw [geom];rfl
  have len:u.getReg .x8=W (htL 3):=by change LoadKind.w.fromWord (s.getMem 0xfffe48) 4=_;rw [geom];rfl
  have off:u.getReg .x18=SignWotsCall.addr 3:=by change s.getMem 0xffdef0+12=_;rw [base];rfl
  let v:=ctr3.res.toState u
  have b:=path_steps ctr3 (s:=u) trivial (pin_entry (init_entry u (by rfl)) off)
  have z:v.getReg .x14=0:=congrArg (fun x:BitVec 32=>x.signExtend 64) zero
  have c:=path_steps init3 (s:=v) trivial (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (init_entry v (by rfl)) z) (show v.getReg .x21=W 3 from rfl)) ht) h.one) limit)
  refine ⟨_,_,(a.trans b).trans c,by decide +kernel,rfl,⟨rfl,?_,rfl,?_,rfl,rfl,rfl⟩,⟨rfl,h.cursor,len,rfl,rfl,rfl⟩,rfl,rfl⟩
  · change (s.getReg .x9 >>> (8:Nat))=_;rw [h.position];exact shift p 3
  · change BinOp.eval (.w .add) (rv64_remu (s.getReg .x9) (W 256)) 0=_
    rw [h.position];change BinOp.eval (.w .add) (rv64_remu (W (layerPosition p 3)) (W (2^htH 3))) 0=_;rw [residue p 3];exact norm _ (lt_of_lt_of_le (coord_small p 3) (SignHtResult.physical 3).2.1)
theorem head (s:MachineState)(p:Position)(l:Fin 4)(h:Header s p l)(zero:SignWotsCall.ctr s l 0)
    (data:SignDecodeData.Present s)(base:s.getMem 0xffdef0=0xfff25c):∃ t k,Steps Images.signImage s 17 k t ∧ k≤100 ∧ Ready s t l p:=by
  fin_cases l
  · exact head0 s p h zero data base
  · exact head1 s p h zero data base
  · exact head2 s p h zero data base
  · exact head3 s p h zero data base
end ShrincsGolfCandidate.Sparse2928.SignController
#print axioms ShrincsGolfCandidate.Sparse2928.SignController.head

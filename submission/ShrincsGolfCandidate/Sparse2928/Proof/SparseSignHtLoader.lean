import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtActivate
namespace ShrincsGolfCandidate.Sparse2928.SignHtActivate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
structure Loaded (s t:MachineState) (l:Fin 4) (lf:BitVec 12) (tree:Word):Prop where
  row:SignHtArrayClear.Row t 0
  stack:t.getReg .x2=sp
  count:t.getReg .x9=W (htL l)
  layer:t.getReg .x13=(BitVec.ofNat 4 l.val).setWidth 64
  target:t.getReg .x15=lf.setWidth 64
  treeReg:t.getReg .x19=tree
  out:t.getReg .x22=0xffe0d8
  width:t.getReg .x23=W (htW l)
  buffer:t.getReg .x24=0xffdc98
  height:t.getReg .x25=W (htH l)
  digits:t.getReg .x27=W (htL l)
  save:t.getMem 0xff7a50=SignTreeEntry.savedSlots l
  ptr:t.getMem 0xff79f8=0xffdf18
  secret:t.getMem 0xff7a48=16
  saved:SignHtReturn.Saved t s
  mem(a:Word):frame a→t.getMem a=s.getMem a
shrincs_block load0:=pathRun {} Images.signImage 0x217c 17 0x2138 (pin (pin SymState.init .x2 sp) .x11 0xfffe18)
private theorem loaded0 (s u:MachineState) (lf:BitVec 12) (tree:Word) (ds:Fin (htL 0)→Nat)
    (a:SignTreeEntry.Arguments s 0 lf tree ds) (h:Hdr s u 0) (data:SignDecodeData.Present s):
    ∃ t,Steps Images.signImage u 17 17 t ∧ Loaded s t 0 lf tree:=by
  have path:=path_steps load0 (s:=u) trivial (pin_entry (pin_entry (init_entry u h.pc) h.stack) h.data)
  have val0:u.getMem 0xfffe18=0x1500000009:=(h.mem _ (by decide)).trans (g s data 0)
  have val1:u.getMem 0xfffe20=0x1d200000037:=(h.mem _ (by decide)).trans (m s data 0)
  have r (reg:Reg) (hr:reg∉[Reg.x2,.x5,.x11]):=h.regs reg hr
  let t:=load0.res.toState u
  have mem(addr:Word)(bound:addr.toNat<0xff79f8 ∨ 0xff7a58≤addr.toNat):t.getMem addr=u.getMem addr:=
    result_frame_outside_constants load0.res u 0xff79f8 0xff7a58 addr bound (by decide +kernel)
  refine ⟨_,path,⟨rfl,rfl,rfl⟩,rfl,?_,(r _ (by decide)).trans a.layer,(r _ (by decide)).trans a.leaf,(r _ (by decide)).trans a.tree_,
    (r _ (by decide)).trans a.root,?_,rfl,?_,?_,(r _ (by decide)).trans a.proof,(r _ (by decide)).trans a.digits,(r _ (by decide)).trans a.key,?_,?_⟩
  · change BinOp.eval (.w .add) (LoadKind.wu.fromWord (u.getMem 0xfffe18) 4) 0=_;rw [val0];rfl
  · change LoadKind.w.fromWord (u.getMem 0xfffe20) 0=_;rw [val1];rfl
  · change LoadKind.w.fromWord (u.getMem 0xfffe18) 0=_;rw [val0];rfl
  · change LoadKind.wu.fromWord (u.getMem 0xfffe18) 4=_;rw [val0];rfl
  · intro i;apply (mem _ ?_).trans (h.saved i);clear * - i;revert i;decide +kernel
  · intro addr b;unfold frame at b;exact (mem _ (by omega)).trans (h.mem _ (by omega))
shrincs_block load1:=pathRun {} Images.signImage 0x217c 17 0x2138 (pin (pin SymState.init .x2 sp) .x11 0xfffe28)
private theorem loaded1 (s u:MachineState) (lf:BitVec 12) (tree:Word) (ds:Fin (htL 1)→Nat)
    (a:SignTreeEntry.Arguments s 1 lf tree ds) (h:Hdr s u 1) (data:SignDecodeData.Present s):
    ∃ t,Steps Images.signImage u 17 17 t ∧ Loaded s t 1 lf tree:=by
  have path:=path_steps load1 (s:=u) trivial (pin_entry (pin_entry (init_entry u h.pc) h.stack) h.data)
  have val0:u.getMem 0xfffe28=0x1500000009:=(h.mem _ (by decide)).trans (g s data 1)
  have val1:u.getMem 0xfffe30=0x1d200000037:=(h.mem _ (by decide)).trans (m s data 1)
  have r (reg:Reg) (hr:reg∉[Reg.x2,.x5,.x11]):=h.regs reg hr
  let t:=load1.res.toState u
  have mem(addr:Word)(bound:addr.toNat<0xff79f8 ∨ 0xff7a58≤addr.toNat):t.getMem addr=u.getMem addr:=
    result_frame_outside_constants load1.res u 0xff79f8 0xff7a58 addr bound (by decide +kernel)
  refine ⟨_,path,⟨rfl,rfl,rfl⟩,rfl,?_,(r _ (by decide)).trans a.layer,(r _ (by decide)).trans a.leaf,(r _ (by decide)).trans a.tree_,
    (r _ (by decide)).trans a.root,?_,rfl,?_,?_,(r _ (by decide)).trans a.proof,(r _ (by decide)).trans a.digits,(r _ (by decide)).trans a.key,?_,?_⟩
  · change BinOp.eval (.w .add) (LoadKind.wu.fromWord (u.getMem 0xfffe28) 4) 0=_;rw [val0];rfl
  · change LoadKind.w.fromWord (u.getMem 0xfffe30) 0=_;rw [val1];rfl
  · change LoadKind.w.fromWord (u.getMem 0xfffe28) 0=_;rw [val0];rfl
  · change LoadKind.wu.fromWord (u.getMem 0xfffe28) 4=_;rw [val0];rfl
  · intro i;apply (mem _ ?_).trans (h.saved i);clear * - i;revert i;decide +kernel
  · intro addr b;unfold frame at b;exact (mem _ (by omega)).trans (h.mem _ (by omega))
shrincs_block load2:=pathRun {} Images.signImage 0x217c 17 0x2138 (pin (pin SymState.init .x2 sp) .x11 0xfffe38)
private theorem loaded2 (s u:MachineState) (lf:BitVec 12) (tree:Word) (ds:Fin (htL 2)→Nat)
    (a:SignTreeEntry.Arguments s 2 lf tree ds) (h:Hdr s u 2) (data:SignDecodeData.Present s):
    ∃ t,Steps Images.signImage u 17 17 t ∧ Loaded s t 2 lf tree:=by
  have path:=path_steps load2 (s:=u) trivial (pin_entry (pin_entry (init_entry u h.pc) h.stack) h.data)
  have val0:u.getMem 0xfffe38=0x160000000a:=(h.mem _ (by decide)).trans (g s data 2)
  have val1:u.getMem 0xfffe40=0x1a20000002c:=(h.mem _ (by decide)).trans (m s data 2)
  have r (reg:Reg) (hr:reg∉[Reg.x2,.x5,.x11]):=h.regs reg hr
  let t:=load2.res.toState u
  have mem(addr:Word)(bound:addr.toNat<0xff79f8 ∨ 0xff7a58≤addr.toNat):t.getMem addr=u.getMem addr:=
    result_frame_outside_constants load2.res u 0xff79f8 0xff7a58 addr bound (by decide +kernel)
  refine ⟨_,path,⟨rfl,rfl,rfl⟩,rfl,?_,(r _ (by decide)).trans a.layer,(r _ (by decide)).trans a.leaf,(r _ (by decide)).trans a.tree_,
    (r _ (by decide)).trans a.root,?_,rfl,?_,?_,(r _ (by decide)).trans a.proof,(r _ (by decide)).trans a.digits,(r _ (by decide)).trans a.key,?_,?_⟩
  · change BinOp.eval (.w .add) (LoadKind.wu.fromWord (u.getMem 0xfffe38) 4) 0=_;rw [val0];rfl
  · change LoadKind.w.fromWord (u.getMem 0xfffe40) 0=_;rw [val1];rfl
  · change LoadKind.w.fromWord (u.getMem 0xfffe38) 0=_;rw [val0];rfl
  · change LoadKind.wu.fromWord (u.getMem 0xfffe38) 4=_;rw [val0];rfl
  · intro i;apply (mem _ ?_).trans (h.saved i);clear * - i;revert i;decide +kernel
  · intro addr b;unfold frame at b;exact (mem _ (by omega)).trans (h.mem _ (by omega))
shrincs_block load3:=pathRun {} Images.signImage 0x217c 17 0x2138 (pin (pin SymState.init .x2 sp) .x11 0xfffe48)
private theorem loaded3 (s u:MachineState) (lf:BitVec 12) (tree:Word) (ds:Fin (htL 3)→Nat)
    (a:SignTreeEntry.Arguments s 3 lf tree ds) (h:Hdr s u 3) (data:SignDecodeData.Present s):
    ∃ t,Steps Images.signImage u 17 17 t ∧ Loaded s t 3 lf tree:=by
  have path:=path_steps load3 (s:=u) trivial (pin_entry (pin_entry (init_entry u h.pc) h.stack) h.data)
  have val0:u.getMem 0xfffe48=0x1400000008:=(h.mem _ (by decide)).trans (g s data 3)
  have val1:u.getMem 0xfffe50=0x21000000047:=(h.mem _ (by decide)).trans (m s data 3)
  have r (reg:Reg) (hr:reg∉[Reg.x2,.x5,.x11]):=h.regs reg hr
  let t:=load3.res.toState u
  have mem(addr:Word)(bound:addr.toNat<0xff79f8 ∨ 0xff7a58≤addr.toNat):t.getMem addr=u.getMem addr:=
    result_frame_outside_constants load3.res u 0xff79f8 0xff7a58 addr bound (by decide +kernel)
  refine ⟨_,path,⟨rfl,rfl,rfl⟩,rfl,?_,(r _ (by decide)).trans a.layer,(r _ (by decide)).trans a.leaf,(r _ (by decide)).trans a.tree_,
    (r _ (by decide)).trans a.root,?_,rfl,?_,?_,(r _ (by decide)).trans a.proof,(r _ (by decide)).trans a.digits,(r _ (by decide)).trans a.key,?_,?_⟩
  · change BinOp.eval (.w .add) (LoadKind.wu.fromWord (u.getMem 0xfffe48) 4) 0=_;rw [val0];rfl
  · change LoadKind.w.fromWord (u.getMem 0xfffe50) 0=_;rw [val1];rfl
  · change LoadKind.w.fromWord (u.getMem 0xfffe48) 0=_;rw [val0];rfl
  · change LoadKind.wu.fromWord (u.getMem 0xfffe48) 4=_;rw [val0];rfl
  · intro i;apply (mem _ ?_).trans (h.saved i);clear * - i;revert i;decide +kernel
  · intro addr b;unfold frame at b;exact (mem _ (by omega)).trans (h.mem _ (by omega))
theorem loaded (s:MachineState) (l:Fin 4) (lf:BitVec 12) (tree:Word) (ds:Fin (htL l)→Nat) (a:SignTreeEntry.Arguments s l lf tree ds)
    (data:SignDecodeData.Present s):∃ t,Steps Images.signImage s 39 39 t ∧ Loaded s t l lf tree:=by
  obtain ⟨u,path,hh⟩:=head s l a.pc a.stack a.layer
  have p : ∃ t,Steps Images.signImage u 17 17 t ∧ Loaded s t l lf tree:=by
    fin_cases l
    · exact loaded0 s u lf tree ds a hh data
    · exact loaded1 s u lf tree ds a hh data
    · exact loaded2 s u lf tree ds a hh data
    · exact loaded3 s u lf tree ds a hh data
  obtain ⟨t,part,v⟩:=p
  exact ⟨t,path.trans part,v⟩
end ShrincsGolfCandidate.Sparse2928.SignHtActivate
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtActivate.loaded

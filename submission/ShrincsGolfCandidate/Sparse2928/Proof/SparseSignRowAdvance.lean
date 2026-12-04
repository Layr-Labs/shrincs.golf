import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignRowStart
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestCopyTable
namespace ShrincsGolfCandidate.Sparse2928.SignRowAdvance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignRowConfig
set_option maxHeartbeats 800000
set_option maxRecDepth 18000
def pred(r:Fin 11):Fin 11:=⟨r.val-1,by have:=r.isLt;omega⟩
def destination(r:Fin 11):Word:=if r.val=0 then 0x1f0c else 0x1840
shrincs_block exitRow:=symRunAux {} (Images.signCode.drop 519) 0x181c 9 (pin SymState.init .x2 sp)
structure Input(s:MachineState)(r:Fin 11):Prop where
  pc:s.pc=0x1800
  stack:s.getReg .x2=sp
  fixed:SignRowStart.Fixed s
  dig:s.getMem (slot 24)=0xffdffc
  edge:s.getMem (slot 32)=0xffdfd0
  who:s.getMem (slot 40)=0xffdfa4
  tag:s.getMem (slot 48)=SignRowConfig.tag r
  layer:s.getMem (slot 56)=cursor r
  row:s.getMem (slot 288)=W r.val

structure Output(s t:MachineState)(r:Fin 11):Prop where
  pc:t.pc=destination r
  stack:t.getReg .x2=sp
  nodePtr:t.getReg .x26=0xffe178
  fixed:SignRowStart.Fixed t
  next:r.val≠0→SignRowConfig.Seed t (pred r)
  mem(a:Word):SignForestCopyTable.outside a→t.getMem a=s.getMem a
  table(j:Fin 256)(k:Fin 3):t.getMem (SignCrownPair.lane j.val k.val)=s.getMem (SignForestCopyTable.word j.val k)

theorem run(s:MachineState)(r:Fin 11)(h:Input s r):∃t,Steps Images.signImage s 36884 36884 t ∧ Output s t r:=by
  obtain ⟨u,move,c⟩:=SignForestCopyTable.run s h.pc h.stack
  have stack:u.getReg .x2=sp:=(c.regs _ rfl).trans h.stack
  have path:=block_steps exitRow (codeAt_drop Images.signImage 0x181c 519 rfl (by decide)) trivial (pin_entry (init_entry u c.pc) stack)
  let t:=exitRow.res.toState u
  have stored(a:Word)(ha:SignForestCopyTable.outside a):t.getMem a=s.getMem a:=c.mem a ha
  have low(n:Fin 300):t.getMem (slot n.val)=s.getMem (slot n.val):=by apply stored;unfold SignForestCopyTable.outside;revert n;decide +kernel
  have rdr:u.getMem 0xffaae0=W r.val:=(low 288).trans h.row
  have pc:t.pc=destination r:=by
    change (if u.getMem 0xffaae0==0 then (0x1f0c:Word) else 0x1840)=_;rw [rdr];clear * - r;revert r;decide +kernel
  have sig:t.getReg .x26=0xffe178:=(low 88).trans h.fixed.savedSig
  have eq(reg:Reg)(hr:reg∈[Reg.x21,.x22,.x23,.x24,.x25,.x27]):t.getReg reg=s.getReg reg:=by
    have k:SignForestCopyTable.keep reg=true:=by cases reg <;> first | rfl | simp at hr
    have z:t.getReg reg=u.getReg reg:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    exact z.trans (c.regs reg k)
  have fixed:SignRowStart.Fixed t:=⟨(eq _ (by decide)).trans h.fixed.chain,(eq _ (by decide)).trans h.fixed.hash,
    (eq _ (by decide)).trans h.fixed.reader,(eq _ (by decide)).trans h.fixed.bitbase,
    (eq _ (by decide)).trans h.fixed.output,(eq _ (by decide)).trans h.fixed.scratch,(low 64).trans h.fixed.savedReader,
    (low 88).trans h.fixed.savedSig,(low 16).trans h.fixed.rootDst,(low 144).trans h.fixed.key,
    (stored _ (Or.inr (by decide))).trans h.fixed.returnPc⟩
  refine ⟨t,move.trans path,pc,rfl,sig,fixed,?_,stored,c.copied⟩
  intro hr
  refine ⟨pc.trans (if_neg hr),rfl,?_,?_,?_,sig,(low 24).trans h.dig,(low 32).trans h.edge,(low 40).trans h.who⟩
  · change u.getMem 0xffaae0+(-1)=_;rw [rdr];clear * - r hr;revert r;decide +kernel
  · change u.getMem 0xffa9f8+5=_;rw [show u.getMem 0xffa9f8=cursor r from (low 56).trans h.layer];clear * - r hr;revert r;decide +kernel
  · change u.getMem 0xffa9f0+(-4096)=_;rw [show u.getMem 0xffa9f0=tag r from (low 48).trans h.tag];clear * - r hr;revert r;decide +kernel
end ShrincsGolfCandidate.Sparse2928.SignRowAdvance
#print axioms ShrincsGolfCandidate.Sparse2928.SignRowAdvance.run

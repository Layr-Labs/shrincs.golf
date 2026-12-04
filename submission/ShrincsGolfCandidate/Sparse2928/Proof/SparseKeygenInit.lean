import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenArrayClear
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenAllLeaves
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenLoader
namespace ShrincsGolfCandidate.Sparse2928.KeygenInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

def pre := pin (pin (pin (pin (pin (pin (pin (pin (pin (pin (SymState.init) .x2 0xff99b0) .x9 20) .x13 3) .x15 0xffffffffffffffff) .x19 0) .x22 0xffff90) .x23 71) .x24 0xfffce8) .x25 8) .x27 20
shrincs_block configure := pathRun {} Images.keygenImage 0x1270 84 0x10cc pre

structure MerkleMem (s : MachineState) : Prop where
  dest : s.getMem 0xff99d8=0xffff90
  target : s.getMem 0xff99d0=0xffffffffffffffff
  ht : s.getMem 0xff99c8=8
  number : s.getMem 0xff99c0=256
  select : s.getMem 0xff9aa0=0
  header : s.getMem 0xff9a00=12288
  treeReturn : s.getMem 0xffff28=0x1728
  keyReturn : s.getMem 0xffffb8=0x1010
  publicOut : s.getMem 0xffff20=32

theorem ready (s : MachineState) (sk : SecretKey) (h : KeygenLoader.First s sk) :
    ∃ k t,Steps Images.keygenImage s k k t ∧ k≤5204 ∧ KeygenLeafRound.Config t sk ∧
      t.pc=0x1270 ∧ t.getReg .x9=20 ∧ t.getReg .x18=0 ∧ MerkleMem t := by
  obtain ⟨u,a,f,state⟩:=KeygenArrayClear.allRows s ⟨h.pc,h.cursor,h.endPtr⟩
  have b:=path_steps configure (s:=u) trivial (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (init_entry u state.pc) ((f.regs .x2 rfl).trans h.stack)) ((f.regs .x9 rfl).trans h.ctr)) ((f.regs .x13 rfl).trans h.layer)) ((f.regs .x15 rfl).trans h.target)) ((f.regs .x19 rfl).trans h.tree)) ((f.regs .x22 rfl).trans h.root)) ((f.regs .x23 rfl).trans h.width)) ((f.regs .x24 rfl).trans h.buf)) ((f.regs .x25 rfl).trans h.height)) ((f.regs .x27 rfl).trans h.digits))
  have guard : u.getMem 0xff9aa0=0 := (f.mem _ (Or.inl (by decide))).trans h.guard
  have secret : u.getMem 0xff9a98=16 := (f.mem _ (Or.inl (by decide))).trans h.secret
  let t:=configure.res.toState u
  refine ⟨_,t,a.trans b,by decide +kernel,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,?_,secret,
    (f.mem _ (Or.inl (by decide))).trans h.low,(f.mem _ (Or.inl (by decide))).trans h.high,
    ?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,guard,rfl,
    (f.mem _ (Or.inr (by decide))).trans h.htreeRet,(f.mem _ (Or.inr (by decide))).trans h.keygenRet,
    (f.mem _ (Or.inr (by decide))).trans h.dest⟩
  · change BinOp.eval .sltu 0 (u.getMem 0xff9aa0)=_;rw [guard];rfl
  · intro j;fin_cases j <;> rfl
  · change (BinOp.eval .sltu (u.getMem 0xff9aa0) 1)+0xffffffffffffffff=_
    rw [guard];rfl

theorem run (sk : SecretKey) :
    ∃ k s, Steps Images.keygenImage (KeygenLoader.loaded sk) k k s ∧ k≤5674 ∧
      KeygenLeafRound.Config s sk ∧ s.pc=0x1270 ∧ s.getReg .x9=20 ∧ s.getReg .x18=0 ∧ MerkleMem s := by
  obtain ⟨k,s,load,hk,first⟩:=KeygenLoader.run sk
  obtain ⟨k',u,st,hu,cfg,pc,x9,idx,mem⟩:=ready s sk first
  exact ⟨_,u,load.trans st,by omega,cfg,pc,x9,idx,mem⟩

theorem merkle_frame {s t : MachineState} {roots : Fin 256→Node} (row : KeygenAllLeaves.Row s t roots 256)
    (inputs : MerkleMem s) : MerkleMem t := by
  constructor
  all_goals first
    | exact (row.mem _ (by unfold KeygenAllLeaves.area KeygenLeafRound.outside;decide)).trans inputs.dest
    | exact (row.mem _ (by unfold KeygenAllLeaves.area KeygenLeafRound.outside;decide)).trans inputs.target
    | exact (row.mem _ (by unfold KeygenAllLeaves.area KeygenLeafRound.outside;decide)).trans inputs.ht
    | exact (row.mem _ (by unfold KeygenAllLeaves.area KeygenLeafRound.outside;decide)).trans inputs.number
    | exact (row.mem _ (by unfold KeygenAllLeaves.area KeygenLeafRound.outside;decide)).trans inputs.select
    | exact (row.mem _ (by unfold KeygenAllLeaves.area KeygenLeafRound.outside;decide)).trans inputs.header
    | exact (row.mem _ (by unfold KeygenAllLeaves.area KeygenLeafRound.outside;decide)).trans inputs.treeReturn
    | exact (row.mem _ (by unfold KeygenAllLeaves.area KeygenLeafRound.outside;decide)).trans inputs.keyReturn
    | exact (row.mem _ (by unfold KeygenAllLeaves.area KeygenLeafRound.outside;decide)).trans inputs.publicOut

theorem generated (answer : Tape) (i : Nat) (sk : SecretKey) :
    ∃ s k c t,Trace Images.keygenImage answer i (KeygenLoader.loaded sk) k c 365056 363776 t ∧
      k≤11525674 ∧ c≤66053674 ∧ KeygenAllLeaves.Row s t (KeygenAllLeaves.leaves answer i sk) 256 ∧
      t.pc=0x1510 ∧ t.getReg .x2=0xff99b0 ∧ t.getReg .x24=0xfffce8 ∧ t.getReg .x19=0 ∧ MerkleMem t := by
  obtain ⟨n,s,st,hn,config,pc,cnt,idx,inputs⟩:=run sk
  obtain ⟨k,c,t,phys,hk,hc,row⟩:=KeygenAllLeaves.run answer i sk s config pc cnt idx 256 (by decide)
  exact ⟨s,_,_,t,Trace.ordinary st phys,by omega,by omega,row,row.pc,
    (row.regs _ (by unfold KeygenLeafStart.held;decide)).trans config.stack,
    (row.regs _ (by unfold KeygenLeafStart.held;decide)).trans config.buf,
    (row.regs _ (by unfold KeygenLeafStart.held;decide)).trans config.tree,merkle_frame row inputs⟩
end ShrincsGolfCandidate.Sparse2928.KeygenInit
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenInit.generated

import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLeafStart
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLeafStore
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLeafGather
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtEnds
namespace ShrincsGolfCandidate.Sparse2928.SignHtLeafRound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

structure Config (s:MachineState) (sk:SecretKey) (l:Fin 4) (target:Fin 1024) (tree:Word) (ds:Fin (htL l)→Fin 71):Prop where
  stack:s.getReg .x2=sp
  one:s.getReg .x8=1
  treeReg:s.getReg .x19=tree
  sub:s.getReg .x22=0xffdca8
  steps:s.getReg .x23=W (SignHtEnds.length l).val
  buf:s.getReg .x24=W src
  pad:s.getReg .x25=0xffdcb8
  limit:s.getReg .x27=W (htL l)
  base:s.getMem 0xff79b0=W (4096*l.val)
  enabled:s.getMem 0xff7990=1
  selected:s.getMem 0xff79a0=W target.val
  layer:s.getMem 0xff7a40=W (16*l.val)
  treeBytes(j:Fin 7):s.getMem (W (0xff7a38-8*j.val))=tree >>> (8*(j.val+1))
  secret:s.getMem 0xff7a48=16
  low:s.getMem 16=(Frames.seed sk).1
  high:s.getMem 24=(Frames.seed sk).2
  mask:s.getMem 0xff7a00=(-1)
  save:s.getMem 0xff7a50=SignTreeEntry.savedSlots l
  ptr:s.getMem 0xff79f8=0xffdf18
  words (d:Fin (htL l)):s.getWord32 (SignHtSeedChoice.loc d.val)=(W (ds d).val).truncate 32
  count:s.getMem 0xff79a8=W (htL l)
  type:s.getMem 0xff79c8=W (256+4096*l.val)
  len:s.getMem 0xff79c0=384
  stop:s.getMem 0xff7998=0xffde18
  padAddr:s.getMem 0xff79b8=SignHtLeafGather.pad l
  size:s.getMem 0xff79e0=W (2+2*htL l)
  padded:s.getMem 0xff79d8=48
  leaves:s.getMem 0xff79d0=W (htN l)

def hit (leaf target:Nat) : Bool:=decide (leaf=target)

theorem wordStable {s t:MachineState} (j:Fin 22) (f:∀ a,SignHtLeafStart.area a→t.getMem a=s.getMem a) :
    t.getWord32 (SignHtSeedChoice.loc j.val)=s.getWord32 (SignHtSeedChoice.loc j.val) :=by
  apply congrArg (fun a=>extractWord32 a (byteOffset (SignHtSeedChoice.loc j.val)/4))
  apply f;unfold SignHtLeafStart.area;clear * - j;revert j;decide +kernel

theorem prepare {s u:MachineState} {sk:SecretKey} {l:Fin 4} {leaf target: Fin 1024} {tree:Word} {ds:Fin (htL l)→Fin 71}
    (cfg:Config s sk l target tree ds) (st:SignHtLeafStart.Output s u l leaf.val target.val):
    SignHtEnds.Config u sk l leaf.val ds (hit leaf.val target.val) tree :=by
  have words (d:Fin (htL l)):u.getWord32 (SignHtSeedChoice.loc d.val)=(W (ds d).val).truncate 32:=
    (wordStable (SignHtEnds.asDigit d) st.mem).trans (cfg.words d)
  have lim: u.getReg .x27=W (htL l):=(st.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.limit
  refine ⟨⟨⟨st.pc,?_,?_,?_,st.core,st.digit,st.leaf,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,words (SignHtEnds.zero l)⟩,words,lim,st.pc,st.digit⟩
  any_goals first
    | exact (st.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.stack
    | exact (st.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.sub
    | exact (st.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.buf
    | exact (st.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.one
    | exact (st.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.treeReg
    | exact (st.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.steps
    | exact (st.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.pad
    | exact (st.mem _ (by unfold SignHtLeafStart.area;decide)).trans cfg.layer
    | exact (st.mem _ (by unfold SignHtLeafStart.area;decide)).trans cfg.secret
    | exact (st.mem _ (by unfold SignHtLeafStart.area;decide)).trans cfg.low
    | exact (st.mem _ (by unfold SignHtLeafStart.area;decide)).trans cfg.high
    | exact (st.mem _ (by unfold SignHtLeafStart.area;decide)).trans cfg.save
    | exact (st.mem _ (by unfold SignHtLeafStart.area;decide)).trans cfg.mask
    | exact (st.mem _ (by unfold SignHtLeafStart.area;decide)).trans cfg.ptr
    | simpa only [hit,decide_eq_true_eq] using st.selected
  intro j;apply (st.mem _ ?_).trans (cfg.treeBytes j)
  unfold SignHtLeafStart.area;clear * - j;revert j;decide +kernel

def protectedMem (a:Word) := (a.toNat<src ∨ 0xffde18≤a.toNat) ∧ (a.toNat<dst ∨ dst+32≤a.toNat) ∧ SignHtLeafStart.area a
theorem work {l:Fin 4} (j:Fin (htL l)) (k:Fin 3):SignHtLeafGather.lane j.val k.val=SignHtEnds.atWord j.val k := by
  change W (0xff7a58+24*j.val+8*k.val)=W (0xff7a58+24*j.val)+W (8*k.val); exact BitVec.ofNat_add _ _

theorem gather {s u t:MachineState} {sk:SecretKey} {l:Fin 4} {leaf target: Fin 1024} {tree:Word} {ds:Fin (htL l)→Fin 71}
    {tips:Fin (htL l)→Node129×Option Node129} (cfg:Config s sk l target tree ds)
    (st:SignHtLeafStart.Output s u l leaf.val target.val) (row:SignHtEnds.Row u t l tips (htL l)):
    SignHtLeafGather.Input t l leaf.val tree (fun j=>(tips j).1) :=by
  have R (r:Reg) (hr:SignHtLeafStart.held r):t.getReg r=s.getReg r:=by
    apply (row.regs r ?_).trans (st.regs r hr)
    cases r <;> first | (unfold SignHtEnds.regHeld SignHtSeedHead.holds;decide) | exact False.elim (absurd hr (by unfold SignHtLeafStart.held;decide))
  have M (a:Word) (a1:SignHtEnds.protectedMem a) (small:a.toNat<0xffe178) (a2:SignHtLeafStart.area a):t.getMem a=s.getMem a:=
    (SignHtEnds.inherited row a a1 small).trans (st.mem a a2)
  refine ⟨row.pc.trans (if_pos rfl),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  any_goals first
    | exact (R _ (by unfold SignHtLeafStart.held;decide)).trans cfg.stack
    | exact (R _ (by unfold SignHtLeafStart.held;decide)).trans cfg.buf
    | exact (R _ (by unfold SignHtLeafStart.held;decide)).trans cfg.treeReg
    | exact (R _ (by unfold SignHtLeafStart.held;decide)).trans cfg.limit
  any_goals first
    | exact (M _ (by unfold SignHtEnds.protectedMem SignHtSeedDraw.protectedMem;decide) (by decide) (by unfold SignHtLeafStart.area;decide)).trans cfg.count
    | exact (M _ (by unfold SignHtEnds.protectedMem SignHtSeedDraw.protectedMem;decide) (by decide) (by unfold SignHtLeafStart.area;decide)).trans cfg.type
    | exact (M _ (by unfold SignHtEnds.protectedMem SignHtSeedDraw.protectedMem;decide) (by decide) (by unfold SignHtLeafStart.area;decide)).trans cfg.len
    | exact (M _ (by unfold SignHtEnds.protectedMem SignHtSeedDraw.protectedMem;decide) (by decide) (by unfold SignHtLeafStart.area;decide)).trans cfg.stop
    | exact (M _ (by unfold SignHtEnds.protectedMem SignHtSeedDraw.protectedMem;decide) (by decide) (by unfold SignHtLeafStart.area;decide)).trans cfg.padAddr
    | exact (M _ (by unfold SignHtEnds.protectedMem SignHtSeedDraw.protectedMem;decide) (by decide) (by unfold SignHtLeafStart.area;decide)).trans cfg.size
    | exact (M _ (by unfold SignHtEnds.protectedMem SignHtSeedDraw.protectedMem;decide) (by decide) (by unfold SignHtLeafStart.area;decide)).trans cfg.padded
    | exact (SignHtEnds.inherited row _ (by unfold SignHtEnds.protectedMem SignHtSeedDraw.protectedMem;decide) (by decide)).trans st.savedLeaf
    | exact (SignHtEnds.inherited row _ (by unfold SignHtEnds.protectedMem SignHtSeedDraw.protectedMem;decide) (by decide)).trans st.savedShift
  · intro j;exact (congrArg t.getMem (work j 0)).trans (row.tips j j.isLt 0)
  · intro j;exact (congrArg t.getMem (work j 1)).trans (row.tips j j.isLt 1)
  · intro j;exact (congrArg t.getMem (work j 2)).trans (row.tips j j.isLt 2)

end ShrincsGolfCandidate.Sparse2928.SignHtLeafRound
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtLeafRound.gather

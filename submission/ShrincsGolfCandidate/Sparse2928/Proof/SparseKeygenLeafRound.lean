import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenLeafStart
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenLeafStore
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenLeafHash
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenEnds
namespace ShrincsGolfCandidate.Sparse2928.KeygenLeafRound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open KeygenChain
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

structure Config (s : MachineState) (sk : SecretKey) : Prop where
  stack : s.getReg .x2=sp
  one : s.getReg .x8=1
  tree : s.getReg .x19=0
  sub : s.getReg .x22=0xfffcf8
  steps : s.getReg .x23=70
  buf : s.getReg .x24=BitVec.ofNat 64 src
  pad : s.getReg .x25=0xfffd08
  limit : s.getReg .x27=20
  base : s.getMem 0xff9a00=12288
  unselected : s.getMem 0xff99e0=0
  layer : s.getMem 0xff9a90=48
  treeBytes (j : Fin 7) : s.getMem (BitVec.ofNat 64 (0xff9a88-8*j.val))=0
  secret : s.getMem 0xff9a98=16
  low : s.getMem 16=(Frames.seed sk).1
  high : s.getMem 24=(Frames.seed sk).2
  null : s.getMem 0xff9a50=0
  count : s.getMem 0xff99f8=20
  type : s.getMem 0xff9a18=12544
  length : s.getMem 0xff9a10=384
  stop : s.getMem 0xff99e8=0xfffe68
  out : s.getMem 0xff9a08=0xfffe38
  nwords : s.getMem 0xff9a30=42
  padded : s.getMem 0xff9a28=48
  leaves : s.getMem 0xff9a20=256

def outside (a : Word) := (a.toNat<0xff9aa8 ∨ 0xff9ce8≤a.toNat) ∧
  (a.toNat<0xfffce8 ∨ 0xfffe68≤a.toNat) ∧ (a.toNat<0xfffea8 ∨ 0xfffec8≤a.toNat) ∧
  a≠0xff9a38 ∧ a≠0xff9a40

def outsideRow (a : Word) (i : Nat) := a≠KeygenLeafStore.slot i ∧ a≠KeygenLeafStore.slot i+8 ∧ a≠KeygenLeafStore.slot i+16
def leafOn (answer : Tape) (i : Nat) (sk : SecretKey) (l : Fin 256) :=
  loNode (answer (i+1420) (Frames.leafRequest 3 l.val 0 (KeygenEnds.ends answer i sk l.val)))

structure Output (s t : MachineState) (l : Fin 256) (root : Node) : Prop where
  pc : t.pc=KeygenLeafStore.next (l.val+1)
  counter : t.getReg .x9=20
  leaf : t.getReg .x18=BitVec.ofNat 64 (l.val+1)
  low : t.getMem (KeygenLeafStore.slot l.val)=root.1
  high : t.getMem (KeygenLeafStore.slot l.val+8)=root.2
  top : t.getMem (KeygenLeafStore.slot l.val+16)=0
  regs (r) : KeygenLeafStart.held r→t.getReg r=s.getReg r
  mem (a) : outside a → outsideRow a l.val → t.getMem a=s.getMem a

private theorem context (s u : MachineState) (sk : SecretKey) (l : Fin 256) (cfg : Config s sk)
    (st : KeygenLeafStart.Output s u l.val) : KeygenTip.Input u sk l.val 0 := by
  refine ⟨⟨st.pc,?_,?_,?_,st.core,st.digit,st.leaf,?_,?_,?_,?_,?_,?_,?_⟩,st.selected,?_,?_,?_⟩
  any_goals first | exact (st.regs _ (by unfold KeygenLeafStart.held;decide)).trans cfg.stack |
    exact (st.regs _ (by unfold KeygenLeafStart.held;decide)).trans cfg.sub |
    exact (st.regs _ (by unfold KeygenLeafStart.held;decide)).trans cfg.buf |
    exact (st.regs _ (by unfold KeygenLeafStart.held;decide)).trans cfg.one |
    exact (st.regs _ (by unfold KeygenLeafStart.held;decide)).trans cfg.tree |
    exact (st.regs _ (by unfold KeygenLeafStart.held;decide)).trans cfg.steps |
    exact (st.regs _ (by unfold KeygenLeafStart.held;decide)).trans cfg.pad
  any_goals first | exact (st.mem _ (by unfold KeygenLeafStart.area;decide)).trans cfg.null |
    exact (st.mem _ (by unfold KeygenLeafStart.area;decide)).trans cfg.layer |
    exact (st.mem _ (by unfold KeygenLeafStart.area;decide)).trans cfg.secret |
    exact (st.mem _ (by unfold KeygenLeafStart.area;decide)).trans cfg.low |
    exact (st.mem _ (by unfold KeygenLeafStart.area;decide)).trans cfg.high
  intro j;apply (st.mem _ ?_).trans (cfg.treeBytes j)
  unfold KeygenLeafStart.area;clear * - j;revert j;decide +kernel

private theorem rowSlot (j : Fin 20) (k : Fin 3) : KeygenLeafPack.slot j.val k.val=KeygenEnds.atWord j.val k.val := by
  revert j k;decide +kernel

theorem run (answer : Tape) (i : Nat) (sk : SecretKey) (l : Fin 256) (s : MachineState) (cfg : Config s sk)
    (pc : s.pc=0x1270) (x9 : s.getReg .x9=20) (ix : s.getReg .x18=BitVec.ofNat 64 l.val) :
    ∃ k c t, Trace Images.keygenImage answer i s k c 1426 1421 t ∧ k≤45000 ∧ c≤258000 ∧
      Output s t l (leafOn answer i sk l) := by
  obtain ⟨u,pro,prep⟩:=KeygenLeafStart.run s l ⟨pc,cfg.stack,x9,ix,cfg.base,cfg.unselected⟩
  have h:=context s u sk l cfg prep
  let v:=KeygenEnds.ends answer i sk l.val
  obtain ⟨k,c,z,hashes,hk,hc,row⟩:=KeygenEnds.run answer i sk l.val u l.isLt h
    ((prep.regs _ (by unfold KeygenLeafStart.held;decide)).trans cfg.limit) 20 (by decide)
  have kept (r) (hr : KeygenLeafStart.held r) : z.getReg r=s.getReg r := by
    apply (row.regs r ?_).trans (prep.regs r hr)
    cases r <;> first | (unfold KeygenEnds.regHeld KeygenTip.kept KeygenSeedHead.holds;decide) | exact False.elim (absurd hr (by unfold KeygenLeafStart.held;decide))
  have mem (a : Word) (hs : outside a) : z.getMem a=s.getMem a :=
    (row.mem a ⟨⟨by have := hs.2.1;omega,hs.2.2.1⟩,by have := hs.1;omega⟩).trans (prep.mem a ⟨hs.1,hs.2.2.2⟩)
  have saved (a : Word) (hs : KeygenEnds.memHeld a) := row.mem a hs
  have input : KeygenLeafHash.Input z l.val v := by
    refine ⟨row.pc,?_,?_,?_,?_,?_,(saved _ (by unfold KeygenEnds.memHeld KeygenTip.outside;decide)).trans prep.savedLeaf,
      (saved _ (by unfold KeygenEnds.memHeld KeygenTip.outside;decide)).trans prep.savedShift,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    any_goals first | exact (kept _ (by unfold KeygenLeafStart.held;decide)).trans cfg.stack |
      exact (kept _ (by unfold KeygenLeafStart.held;decide)).trans cfg.buf |
      exact (kept _ (by unfold KeygenLeafStart.held;decide)).trans cfg.tree |
      exact (kept _ (by unfold KeygenLeafStart.held;decide)).trans cfg.limit
    any_goals first | exact (mem _ (by unfold outside;decide)).trans cfg.count |
      exact (mem _ (by unfold outside;decide)).trans cfg.type |
      exact (mem _ (by unfold outside;decide)).trans cfg.length |
      exact (mem _ (by unfold outside;decide)).trans cfg.stop |
      exact (mem _ (by unfold outside;decide)).trans cfg.out |
      exact (mem _ (by unfold outside;decide)).trans cfg.nwords |
      exact (mem _ (by unfold outside;decide)).trans cfg.padded
    · intro j;exact (congrArg z.getMem (rowSlot j 0)).trans (row.words j j.isLt 0)
    · intro j;exact (congrArg z.getMem (rowSlot j 1)).trans (row.words j j.isLt 1)
    · intro j;exact (congrArg z.getMem (rowSlot j 2)).trans (row.words j j.isLt 2)
  obtain ⟨kk,cc,y,last,hn,he,hash⟩:=KeygenLeafHash.run answer (i+1420) l.val v z l.isLt input
  have regs (r) (hr : KeygenLeafStart.held r) : y.getReg r=s.getReg r := (hash.regs r hr).trans (kept r hr)
  have stable (a : Word) (ha : outside a) : y.getMem a=s.getMem a := (hash.mem a ha.2.1 ha.2.2.1).trans (mem a ha)
  obtain ⟨t,write,out⟩:=KeygenLeafStore.run y l (leafOn answer i sk l) hash.pc
    ((regs _ (by unfold KeygenLeafStart.held;decide)).trans cfg.stack)
    ((regs _ (by unfold KeygenLeafStart.held;decide)).trans cfg.buf) hash.leaf
    ((stable _ (by unfold outside;decide)).trans cfg.leaves) hash.low hash.high
  have full:=Trace.ordinary pro ((hashes.trans last).trans (Trace.ofSteps write))
  refine ⟨_,_,t,full,by omega,by omega,out.pc,(out.regs .x9 (by unfold KeygenLeafStore.held;decide)).trans hash.count,
    out.leaf,out.lo,out.hi,out.top,?_,?_⟩
  · intro r hr;apply (out.regs r ?_).trans (regs r hr)
    cases r <;> first | (unfold KeygenLeafStore.held;decide) | exact False.elim (absurd hr (by unfold KeygenLeafStart.held;decide))
  · intro a ha hb;exact (out.mem a hb.1 hb.2.1 hb.2.2).trans (stable a ha)

theorem fixed_leaf (h : Hash) (i : Nat) (sk : SecretKey) (l : Fin 256) :
    leafOn (fun _ => h) i sk l=evalWithAnswerFn h (PublicKeygen.leaf sk l.val) := by
  rw [PublicKeygen.eval_leaf];unfold leafOn Frames.topLeaf
  apply congrArg (fun es : Fin 20→Node129=>loNode (h (Frames.leafRequest 3 l.val 0 es)))
  funext d;unfold KeygenEnds.ends
  exact (KeygenTip.fixed_endpoint h _ sk l.val d).trans (PublicKeygen.eval_tip h sk l.val d)
end ShrincsGolfCandidate.Sparse2928.KeygenLeafRound
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenLeafRound.run
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenLeafRound.fixed_leaf

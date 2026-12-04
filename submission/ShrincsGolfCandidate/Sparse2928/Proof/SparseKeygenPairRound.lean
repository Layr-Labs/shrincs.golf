import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenPairStore
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenLevels
namespace ShrincsGolfCandidate.Sparse2928.KeygenPairRound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open KeygenPairHash
set_option maxHeartbeats 650000
set_option maxRecDepth 15000

def combine (answer : Tape) (i j l : Nat) (a b : Node) := loNode (answer i (Frames.pairRequest 2 3 j l 0 (Frames.asWide a) (Frames.asWide b)))
def disjoint (a : Word) (j : Nat) := ∀ k : Fin 3,a≠lane j k.val
def preserved (a : Word) := area a ∧ (a.toNat<0xff9ce8 ∨ 0xffb4e8≤a.toNat)
theorem cap_lt (l : Fin 8) : KeygenLevels.cap l.val≤128 := by revert l;decide +kernel
theorem width (l : Fin 8) : 2*KeygenLevels.cap l.val=KeygenLevels.count l.val := by revert l;decide +kernel

theorem no_write (j : Fin 128) (a : Word) (ha : a.toNat<0xff9ce8 ∨ 0xffb4e8≤a.toNat) : disjoint a j.val := by
  intro k eq
  have val : (lane j.val k.val).toNat=0xff9ce8+24*j.val+8*k.val := by
    unfold lane slot KeygenLeafStore.slot;simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  rw [eq,val] at ha;omega

theorem step (answer : Tape) (i : Nat) (s : MachineState) (l : Fin 8) (j : Fin 128)
    (bound : j.val<KeygenLevels.cap l.val) (h : KeygenLevels.Inner s l.val j.val) (a b : Node)
    (left : ∀ k : Fin 3,s.getMem (lane (2*j.val) k.val)=which a k)
    (right : ∀ k : Fin 3,s.getMem (lane (2*j.val+1) k.val)=which b k) :
    ∃ t,Trace Images.keygenImage answer i s 34 163 1 1 t ∧ KeygenLevels.Inner t l.val (j.val+1) ∧
      (∀ k : Fin 3,t.getMem (lane j.val k.val)=which (combine answer i j.val l.val a b) k) ∧
      ∀ addr : Word,area addr→disjoint addr j.val→t.getMem addr=s.getMem addr := by
  have pc:=h.pc.trans (if_neg (Nat.ne_of_lt bound))
  obtain ⟨u,hash,p⟩:=KeygenPairHash.run answer i s j l a b ⟨pc,h.common.stack,h.start,h.tag,h.common.tree,left,right⟩
  let n : Fin 129:=⟨KeygenLevels.cap l.val,by have:=cap_lt l;omega⟩
  let root:=combine answer i j.val l.val a b
  have preservedReg (r) (hr : held r) := p.regs r hr
  have reg (r : Reg) (hr : r∈[Reg.x24,.x8,.x9,.x31,.x7,.x18]) : u.getReg r=s.getReg r := by
    apply p.regs;cases r <;> first | (unfold held;decide) | exact False.elim (absurd hr (by decide))
  obtain ⟨t,stores,st⟩:=KeygenPairStore.run u j n l root ⟨p.pc,
    (reg _ (by decide)).trans h.common.req,(reg _ (by decide)).trans h.start,(reg _ (by decide)).trans h.dest,
    (reg _ (by decide)).trans h.width,(reg _ (by decide)).trans h.common.step,(reg _ (by decide)).trans h.tag,p.lo,p.hi⟩
  have unchanged (r : Reg) (hr : r∈[Reg.x2,.x6,.x7,.x13,.x16,.x17,.x19,.x22,.x23,.x24,.x25,.x28,.x30,.x31]) :
      t.getReg r=s.getReg r := by
    apply (st.regs r ?_).trans (p.regs r ?_)
    · cases r <;> first | rfl | exact False.elim (absurd hr (by decide))
    · cases r <;> first | (unfold held;decide) | exact False.elim (absurd hr (by decide))
  have mem (addr : Word) (ha : area addr) (hb : disjoint addr j.val) : t.getMem addr=s.getMem addr :=(st.mem addr hb).trans (p.mem addr ha)
  have good (addr : Word) (ha : preserved addr) :=mem addr ha.1 (no_write j addr ha.2)
  have saved : KeygenInit.MerkleMem t := by
    constructor
    all_goals first
      | exact (good _ (by unfold preserved area;decide)).trans h.common.mem.dest
      | exact (good _ (by unfold preserved area;decide)).trans h.common.mem.target
      | exact (good _ (by unfold preserved area;decide)).trans h.common.mem.ht
      | exact (good _ (by unfold preserved area;decide)).trans h.common.mem.number
      | exact (good _ (by unfold preserved area;decide)).trans h.common.mem.select
      | exact (good _ (by unfold preserved area;decide)).trans h.common.mem.header
      | exact (good _ (by unfold preserved area;decide)).trans h.common.mem.treeReturn
      | exact (good _ (by unfold preserved area;decide)).trans h.common.mem.keyReturn
      | exact (good _ (by unfold preserved area;decide)).trans h.common.mem.publicOut
  refine ⟨t,hash.trans (Trace.ofSteps stores),⟨st.pc,(unchanged _ (by decide)).trans h.layer,
    (unchanged _ (by decide)).trans h.header,st.head,st.source,st.target,(unchanged _ (by decide)).trans h.width,
    (unchanged _ (by decide)).trans h.half,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,saved⟩⟩,st.words,mem⟩
  any_goals first | exact (unchanged _ (by decide)).trans h.common.stack |
    exact (unchanged _ (by decide)).trans h.common.tree |
    exact (unchanged _ (by decide)).trans h.common.root |
    exact (unchanged _ (by decide)).trans h.common.req |
    exact (unchanged _ (by decide)).trans h.common.ht |
    exact (unchanged _ (by decide)).trans h.common.one |
    exact (unchanged _ (by decide)).trans h.common.step |
    exact (unchanged _ (by decide)).trans h.common.increase |
    exact (unchanged _ (by decide)).trans h.common.readBase |
    exact (unchanged _ (by decide)).trans h.common.writeBase
end ShrincsGolfCandidate.Sparse2928.KeygenPairRound
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenPairRound.step

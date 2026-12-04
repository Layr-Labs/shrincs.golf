import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtPairStore
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLevels
namespace ShrincsGolfCandidate.Sparse2928.SignHtPairRound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open SignHtPairHash
open _root_.Sparse2928.Digits
set_option maxHeartbeats 650000
set_option maxRecDepth 15000

def combine (answer : Tape) (i j l : Nat) (layer:Fin 4) (tree:Word) (a b : Node) := loNode (answer i (Frames.pairRequest 2 layer.val j l tree (Frames.asWide a) (Frames.asWide b)))
def disjoint (a : Word) (j : Nat) := ∀ k : Fin 3,a≠lane j k.val
def preserved (a : Word) := area a ∧ (a.toNat<0xff7c98 ∨ 0xffdc98≤a.toNat)
theorem cap_lt (layer:Fin 4) (l : Fin 10) : SignHtLevels.cap layer l.val≤512 := by revert layer l;decide +kernel
theorem width (layer:Fin 4) (l : Fin 10) (hh:l.val<htH layer) : 2*SignHtLevels.cap layer l.val=SignHtLevels.count layer l.val := by revert layer l;decide +kernel

theorem no_write (j : Fin 512) (a : Word) (ha : a.toNat<0xff7c98 ∨ 0xffdc98≤a.toNat) : disjoint a j.val := by
  intro k eq
  have val : (lane j.val k.val).toNat=0xff7c98+24*j.val+8*k.val := by
    unfold lane slot ;simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  rw [eq,val] at ha;omega

theorem step (answer : Tape) (i : Nat) (s : MachineState) (l : Fin 10) (j : Fin 512) (layer:Fin 4) (tg:Fin 1024) (tree:Word)
    (bound : j.val<SignHtLevels.cap layer l.val) (h : SignHtLevels.Inner s layer tg tree l.val j.val) (a b : Node)
    (left : ∀ k : Fin 3,s.getMem (lane (2*j.val) k.val)=which a k)
    (right : ∀ k : Fin 3,s.getMem (lane (2*j.val+1) k.val)=which b k) :
    ∃ t,Trace Images.signImage answer i s 34 163 1 1 t ∧ SignHtLevels.Inner t layer tg tree l.val (j.val+1) ∧
      (∀ k : Fin 3,t.getMem (lane j.val k.val)=which (combine answer i j.val l.val layer tree a b) k) ∧
      ∀ addr : Word,area addr→disjoint addr j.val→t.getMem addr=s.getMem addr := by
  have pc:=h.pc.trans (if_neg (Nat.ne_of_lt bound))
  obtain ⟨u,hash,p⟩:=SignHtPairHash.run answer i s j l layer tree a b ⟨pc,h.common.stack,h.start,h.tag,h.common.treeReg,left,right⟩
  let n : Fin 513:=⟨SignHtLevels.cap layer l.val,by have:=cap_lt layer l;omega⟩
  let root:=combine answer i j.val l.val layer tree a b
  have preservedReg (r) (hr : held r) := p.regs r hr
  have reg (r : Reg) (hr : r∈[Reg.x24,.x8,.x9,.x31,.x7,.x18]) : u.getReg r=s.getReg r := by
    apply p.regs;cases r <;> first | (unfold held;decide) | exact False.elim (absurd hr (by decide))
  obtain ⟨t,stores,st⟩:=SignHtPairStore.run u j n l layer root ⟨p.pc,
    (reg _ (by decide)).trans h.common.req,(reg _ (by decide)).trans h.start,(reg _ (by decide)).trans h.dest,
    (reg _ (by decide)).trans h.width,(reg _ (by decide)).trans h.common.step,(reg _ (by decide)).trans h.tag,p.lo,p.hi⟩
  have unchanged (r : Reg) (hr : r∈[Reg.x2,.x6,.x7,.x13,.x16,.x17,.x19,.x22,.x23,.x24,.x25,.x28,.x30,.x31,.x14,.x15,.x29]) :
      t.getReg r=s.getReg r := by
    apply (st.regs r ?_).trans (p.regs r ?_)
    · cases r <;> first | rfl | exact False.elim (absurd hr (by decide))
    · cases r <;> first | (unfold held;decide) | exact False.elim (absurd hr (by decide))
  have mem (addr : Word) (ha : area addr) (hb : disjoint addr j.val) : t.getMem addr=s.getMem addr :=(st.mem addr hb).trans (p.mem addr ha)
  have good (addr : Word) (ha : preserved addr) :=mem addr ha.1 (no_write j addr ha.2)
  have saved: t.getMem 0xff7a50=SignTreeEntry.savedSlots layer := (good _ (by unfold preserved area;decide)).trans h.common.save
  refine ⟨t,hash.trans (Trace.ofSteps stores),⟨st.pc,(unchanged _ (by decide)).trans h.level,
    (unchanged _ (by decide)).trans h.header,st.head,st.source,st.target,(unchanged _ (by decide)).trans h.width,
    (unchanged _ (by decide)).trans h.half,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,saved⟩⟩,st.words,mem⟩
  any_goals first | exact (unchanged _ (by decide)).trans h.common.stack |
    exact (unchanged _ (by decide)).trans h.common.treeReg |
    exact (unchanged _ (by decide)).trans h.common.root |
    exact (unchanged _ (by decide)).trans h.common.req |
    exact (unchanged _ (by decide)).trans h.common.ht |
    exact (unchanged _ (by decide)).trans h.common.one |
    exact (unchanged _ (by decide)).trans h.common.step |
    exact (unchanged _ (by decide)).trans h.common.increase |
    exact (unchanged _ (by decide)).trans h.common.readBase |
    exact (unchanged _ (by decide)).trans h.common.writeBase |
    exact (unchanged _ (by decide)).trans h.common.proof |
    exact (unchanged _ (by decide)).trans h.common.index |
    exact (unchanged _ (by decide)).trans h.common.matrix
end ShrincsGolfCandidate.Sparse2928.SignHtPairRound
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtPairRound.step

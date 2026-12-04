import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafData
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafCommit
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafStore
namespace ShrincsGolfCandidate.Sparse2928.SignLeafFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxRecDepth 16000
set_option maxHeartbeats 850000
abbrev W:=BitVec.ofNat 64
local instance (x:Word):Decidable (SignLeafData.stored x):=by unfold SignLeafData.stored;infer_instance
local instance (x:Word):Decidable (SignLeafCommit.keeps x):=by unfold SignLeafCommit.keeps;infer_instance
def held (r:Reg):= [Reg.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x24,.x25,.x27].contains r
def zone (a:Word):= (a.toNat<0xffaae8 ∨ 0xffab18≤a.toNat) ∧
  (a.toNat<0xffdc98 ∨ 0xffdcf8≤a.toNat)
def child (b:Bool) (x:Node129) : Option Node129:=if b then some x else none
structure Input (s:MachineState) (row i depth owner:Nat) (two:Bool) (addr:Word) (tip ch:Node129) : Prop extends SignLeafData.Input s owner i tip ch where
  limbs:s.getReg .x8=W (SignLeafGather.count two)
  buf:s.getReg .x22=0xffdc98
  endPtr:s.getReg .x27=0xffdcf8
  bank:s.getReg .x25=0xffab18
  cursor:s.getMem 0xffaa58=W (0xffdcc8+16*SignLeafGather.count two)
  raw:s.getMem 0xffaa60+s.getReg .x26=VerifyForestPairs.raw 4 row i 0
  addrReg:s.getReg .x9=addr
  d:s.getMem 0xffaa80=W depth
structure Output (s t:MachineState) (i depth:Nat) (a:BitVec 256):Prop where
  pc:t.pc=SignLeafStore.go i depth
  index:t.getReg .x23=W (i+1)
  leaves (q:Fin 3):t.getMem (SignLeafStore.lane i q.val)=SignGuardPair.which (loNode129 a) q
  regs (r:Reg):held r=true→t.getReg r=s.getReg r
  mem (x:Word):zone x→(∀q:Fin 3,x≠SignLeafStore.lane i q.val)→t.getMem x=s.getMem x

theorem run (ans:Tape) (n:Nat) (row:Fin 11) (i:Fin 16) (depth:Fin 5) (owner:Nat) (two:Bool)
    (addr:Word) (tip ch:Node129) (s:MachineState) (h:Input s row.val i.val depth.val owner two addr tip ch):
    let q:=VerifyForestLeaves.guardQuery row i addr tip (child two ch)
    ∃ t k c,Trace Images.signImage ans n s k c 1 1 t ∧ k≤96 ∧ c≤225 ∧ Output s t i.val depth.val (ans n q) :=by
  intro q
  obtain ⟨a,pre,p⟩:=SignLeafData.run s owner i tip ch h.toInput
  have areg (r) (ok:SignLeafData.held r=true):=p.regs r ok
  have amem (w) (ok:SignLeafData.stored w):=p.mem w ok
  obtain ⟨b,k,gather,bk,g⟩:=SignLeafGather.run a two p.pc
    ⟨(areg _ (by decide)).trans h.stack,(areg _ (by decide)).trans h.limbs,(areg _ (by decide)).trans h.endPtr,
     (amem _ (by decide)).trans h.cursor,p.zero0,p.zero1⟩
  have breg (r) (ok:SignLeafGather.held r=true) (ok':SignLeafData.held r=true):=(g.regs r ok).trans (areg r ok')
  have bmem (w) (ok:w.toNat < 0xffdcc8 ∨ 0xffdcf8 ≤ w.toNat) (ok':SignLeafData.stored w):=(g.mem w ok).trans (amem w ok')
  have hdr:b.getMem 0xffaa60+b.getReg .x26=VerifyForestPairs.raw 4 row i 0:=by
    rw [bmem _ (by decide) (by decide),breg _ (by decide) (by decide),h.raw]
  have mask:b.getReg .x13=SignLeafCommit.mask tip (child two ch):=by
    rw [g.mask,p.x2,p.y2];cases two <;> rfl
  have cl:b.getMem 0xffdcd8=SignLeafCommit.childLo (child two ch):=by rw [g.lo1,p.y0];cases two <;> rfl
  have cr:b.getMem 0xffdce0=SignLeafCommit.childHi (child two ch):=by rw [g.hi1,p.y1];cases two <;> rfl
  obtain ⟨c,hash,ret⟩:=SignLeafCommit.issue ans n row i addr tip (child two ch) b
    ⟨g.pc,(breg _ (by decide) (by decide)).trans h.stack,(breg _ (by decide) (by decide)).trans h.buf,hdr,
     (breg _ (by decide) (by decide)).trans h.addrReg,mask,g.lo0.trans p.x0,g.hi0.trans p.x1,cl,cr,g.zero6,g.zero7⟩
  have creg (r) (hc:SignLeafCommit.held r=true) (hg:SignLeafGather.held r=true) (hd:SignLeafData.held r=true):=(ret.regs r hc).trans (breg r hg hd)
  obtain ⟨t,store,r⟩:=SignLeafStore.run c i depth (ans n q)
    ⟨ret.pc,(creg _ (by decide) (by decide) (by decide)).trans h.stack,
     (creg _ (by decide) (by decide) (by decide)).trans h.buf,(creg _ (by decide) (by decide) (by decide)).trans h.bank,
     (creg _ (by decide) (by decide) (by decide)).trans h.index,
     (ret.mem _ (by decide)).trans ((bmem _ (by decide) (by decide)).trans h.d),ret.lo,ret.hi,ret.next⟩
  refine ⟨t,_,_,(Trace.ordinary (pre.trans gather) hash).trans (Trace.ofSteps store),by omega,by omega,r.pc,r.index,r.written,?_,?_⟩
  · intro v hv
    have all:SignLeafStore.keep v=true ∧ SignLeafCommit.held v=true ∧ SignLeafGather.held v=true ∧ SignLeafData.held v=true:=by cases v <;> first | decide | cases (show false=true from hv)
    exact (r.regs v all.1).trans (creg v all.2.1 all.2.2.1 all.2.2.2)
  · intro w zw no
    rcases zw with ⟨z0,z1⟩
    have ok:SignLeafCommit.keeps w:=by unfold SignLeafCommit.keeps;change (w.toNat<0xffdcb8 ∨ 0xffdcc8≤w.toNat) ∧ (w.toNat<0xffdc98 ∨ 0xffdcb8≤w.toNat);omega
    exact (r.mem w no).trans ((ret.mem w ok).trans (bmem w (by omega) z0))
end ShrincsGolfCandidate.Sparse2928.SignLeafFinish
#print axioms ShrincsGolfCandidate.Sparse2928.SignLeafFinish.run

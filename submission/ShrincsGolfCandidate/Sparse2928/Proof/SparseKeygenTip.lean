import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenSeedCopy
import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicKeygen
namespace ShrincsGolfCandidate.Sparse2928.KeygenTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open KeygenChain
set_option maxHeartbeats 820000
set_option maxRecDepth 14000

structure Input (s : MachineState) (sk : SecretKey) (l d : Nat) extends KeygenSeedHead.Input s sk l d where
  keep : s.getReg .x21=0
  count : s.getReg .x23=70
  padding : s.getReg .x25=0xfffd08
  null : s.getMem 0xff9a50=0

def outside (a : Word) := (a.toNat<0xfffce8 ∨ 0xfffd28≤a.toNat) ∧
  (a.toNat<0xfffea8 ∨ 0xfffec8≤a.toNat)
def kept := KeygenSeedHead.holds

structure Frame (s t : MachineState) : Prop where
  regs (r) : kept r → t.getReg r=s.getReg r
  mem (a) : outside a → t.getMem a=s.getMem a

theorem seed_packet (s t : MachineState) {u : MachineState} (sk : SecretKey) (l d : Nat)
    (head : KeygenSeedHead.Output s u sk l d) (copy : KeygenSeedCopy.Packet u t) :
    hashInput t=Frames.seedRequest (Frames.seed sk) 0 3 l d 0 := by
  rw [hashInput_words t src 0 copy.src copy.size (by decide) (by decide)]
  unfold Frames.seedRequest qBlock1 packWords
  apply congrArg (fun v => (⟨0,BitVec.ofNat 512 v⟩ : Query))
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun w : Word => w.toNat*2^(64*j.val))
  fin_cases j
  · exact (copy.frame.mem _ (by decide)).trans (head.words 0)
  · exact (copy.frame.mem _ (by decide)).trans (head.words 1)
  · exact copy.low.trans head.low
  · exact copy.high.trans head.high
  · exact (copy.frame.mem _ (by decide)).trans (head.words 4)
  · exact (copy.frame.mem _ (by decide)).trans (head.words 5)
  · exact (copy.frame.mem _ (by decide)).trans (head.words 6)
  · exact (copy.frame.mem _ (by decide)).trans (head.words 7)

theorem seed_post_frame (s : MachineState) (a : BitVec 256) (l d : Nat) (h : KeygenSeed.Input s l d) :
    Frame s (KeygenSeed.post s a) := by
  constructor
  · intro r hr
    cases r <;> first | exact h.stack.symm | exact h.save.symm | exact h.req.symm | exact h.pad.symm | rfl | exact False.elim (absurd hr (by unfold kept KeygenSeedHead.holds;decide))
  · intro addr haddr
    obtain ⟨h₁,h₂⟩:=haddr
    apply (result_frame_outside_constants KeygenSeed.load.res (writeHash s a) 0xfffce8 0xfffd28 addr h₁ (by decide +kernel)).trans
    apply writeHash_frame_outside s a addr (BitVec.ofNat 64 dst) h.dest (by decide)
    change addr.toNat<0xfffea8 ∨ 0xfffea8+24<addr.toNat
    omega

theorem indexBytes (d : Fin 20) :
    ((BitVec.ofNat 64 d.val <<< 5) - (BitVec.ofNat 64 d.val <<< 3))=BitVec.ofNat 64 (24*d.val) := by
  revert d;decide +kernel

theorem post_index (s : MachineState) (a : BitVec 256) (d : Nat) (hd : d<20)
    (idx : s.getReg .x20=BitVec.ofNat 64 d) :
    (KeygenSeed.post s a).getReg .x14=BitVec.ofNat 64 (24*d) := by
  change (s.getReg .x20 <<< 5)-(s.getReg .x20 <<< 3)=_
  rw [idx];exact indexBytes ⟨d,hd⟩

def endpoint (answer : Tape) (i : Nat) (sk : SecretKey) (l d : Nat) :=
  let a:=answer i (Frames.seedRequest (Frames.seed sk) 0 3 l d 0)
  KeygenLoop.chainOn answer (i+1) l d 0 (loNode129 a) 70

structure Output (s t : MachineState) (d : Nat) (x : Node129) : Prop where
  pc : t.pc=0x12bc
  lo : t.getReg .x10=x.1
  hi : t.getReg .x11=x.2.1
  top : t.getReg .x12=topBit64 x.2.2
  idx : t.getReg .x14=BitVec.ofNat 64 (24*d)
  frame : Frame s t

theorem run (answer : Tape) (i : Nat) (s : MachineState) (sk : SecretKey) (l d : Nat)
    (hl : l<256) (hd : d<20) (h : Input s sk l d) :
    ∃ k c t,Trace Images.keygenImage answer i s k c 71 71 t ∧ k≤2090 ∧ c≤12700 ∧
      Output s t d (endpoint answer i sk l d) := by
  obtain ⟨u,hp,head⟩:=KeygenSeedHead.run s sk l d hl hd h.toInput
  obtain ⟨k,c,v,hc,hk,hcy,copy⟩:=KeygenSeedCopy.run u head.pc head.ra
    ((head.regs .x2 (by unfold KeygenSeedHead.holds;decide)).trans h.stack) head.dst head.src head.len
  have shared (r : Reg) (hr : kept r) : v.getReg r=s.getReg r := by
    apply (copy.frame.regs r ?_).trans (head.regs r hr)
    cases r <;> first | (unfold KeygenSeedCopy.held;decide) | exact False.elim (absurd hr (by unfold kept KeygenSeedHead.holds;decide))
  have old (a : Word) (ha : a.toNat<0xfffce8 ∨ 0xfffd28≤a.toNat) : v.getMem a=s.getMem a := by
    apply (copy.frame.mem a ?_).trans (head.frame a ha)
    constructor <;> intro eq <;> subst a <;> revert ha <;> decide
  have hh : KeygenSeed.Input v l d := ⟨copy.pc,copy.svc,copy.src,copy.size,copy.dst,
    (shared .x2 (by unfold kept KeygenSeedHead.holds;decide)).trans h.stack,
    (shared .x21 (by unfold kept KeygenSeedHead.holds;decide)).trans h.keep,
    (shared .x24 (by unfold kept KeygenSeedHead.holds;decide)).trans h.buf,
    (shared .x25 (by unfold kept KeygenSeedHead.holds;decide)).trans h.padding,
    (shared .x8 (by unfold kept KeygenSeedHead.holds;decide)).trans h.one,
    (shared .x19 (by unfold kept KeygenSeedHead.holds;decide)).trans h.tree,
    (copy.frame.regs .x18 (by unfold KeygenSeedCopy.held;decide)).trans head.addr,
    (shared .x23 (by unfold kept KeygenSeedHead.holds;decide)).trans h.count,
    (old _ (by decide)).trans h.null⟩
  let a:=answer i (Frames.seedRequest (Frames.seed sk) 0 3 l d 0)
  let w:=KeygenSeed.post v a
  obtain ⟨ks,cs,hs,ns,ys,state⟩:=KeygenSeed.seed answer i v sk l d hh (seed_packet s v sk l d head copy)
  obtain ⟨kr,cr,t,ht,nr,yr,frm,pc,lo,hi,top⟩:=KeygenLoop.full answer (i+1) l d 0 70 (loNode129 a) w hl hd (by decide) state
  have start := Trace.ordinary (hp.trans hc) (hs.trans ht)
  have kp : KeygenSeedHead.prep.res.steps≤46 := by decide +kernel
  have cp : KeygenSeedHead.prep.res.cycles≤46 := by decide +kernel
  have back:=seed_post_frame v a l d hh
  refine ⟨_,_,t,start,by omega,by omega,pc,lo,hi,top,?_,⟨?_,?_⟩⟩
  · exact (frm.regs .x14 rfl).trans (post_index v a d hd ((shared .x20 (by unfold kept KeygenSeedHead.holds;decide)).trans h.digitReg))
  · intro r hr
    apply (frm.regs r ?_).trans ((back.regs r hr).trans (shared r hr))
    cases r <;> first | rfl | exact False.elim (absurd hr (by unfold kept KeygenSeedHead.holds;decide))
  · intro addr ha
    obtain ⟨ha₁,ha₂⟩:=ha
    exact (frm.mem addr (by omega) ha₂).trans ((back.mem addr ⟨ha₁,ha₂⟩).trans (old addr ha₁))

theorem fixed_endpoint (h : Hash) (i : Nat) (sk : SecretKey) (l : Nat) (d : Fin 20) :
    endpoint (fun _ => h) i sk l d.val=evalWithAnswerFn h (PublicKeygen.tip sk l d) := by
  rw [PublicKeygen.eval_tip];unfold endpoint;rw [KeygenLoop.chainOn_const];rfl
end ShrincsGolfCandidate.Sparse2928.KeygenTip
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenTip.run
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenTip.fixed_endpoint

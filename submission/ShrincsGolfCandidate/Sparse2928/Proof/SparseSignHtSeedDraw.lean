import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtSeedHead
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtSeedCopy
namespace ShrincsGolfCandidate.Sparse2928.SignHtSeedDraw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
set_option maxHeartbeats 850000
set_option maxRecDepth 15000
theorem seed_packet (s t : MachineState) {u : MachineState} (sk : SecretKey) (layer l d : Nat) (tree:Word)
    (head : SignHtSeedHead.Output s u sk layer l d tree) (copy : SignHtSeedCopy.Packet u t) :
    hashInput t=Frames.seedRequest (Frames.seed sk) 0 layer l d tree := by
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


def protectedMem (a:Word) := (a.toNat<src ∨ src+64≤a.toNat) ∧ (a.toNat<dst ∨ dst+32≤a.toNat)

structure Output (s t:MachineState) (layer leaf d:Nat) (a:BitVec 256):Prop where
  pc:t.pc=0x2468
  head:t.getReg .x18=VerifyUpperChain.base layer leaf d 0
  regs (r:Reg):SignHtSeedHead.holds r → t.getReg r=s.getReg r
  mem (u:Word):protectedMem u → t.getMem u=s.getMem u
  lo:t.getMem 0xffde58=a.extractLsb' 0 64
  hi:t.getMem 0xffde60=a.extractLsb' 64 64
  top:t.getMem 0xffde68=a.extractLsb' 128 64

theorem run (answer:Tape) (i : Nat) (s:MachineState) (sk:SecretKey) (layer l d:Nat) (tree:Word)
    (hs:layer<4) (hl:l<1024) (hd:d<22) (h : SignHtSeedHead.Input s sk layer l d tree) :
    let q:=Frames.seedRequest (Frames.seed sk) 0 layer l d tree
    ∃ t k c, Trace Images.signImage answer i s k c 1 1 t ∧ k≤162 ∧ c≤291 ∧ Output s t layer l d (answer i q) := by
  intro q
  obtain ⟨u,hp,head⟩:=SignHtSeedHead.run s sk layer l d tree hs hl hd h
  obtain ⟨k,c,v,hc,hk,hcy,copy⟩:=SignHtSeedCopy.run u head.pc head.ra
    ((head.regs .x2 (by unfold SignHtSeedHead.holds;decide)).trans h.stack) head.dst head.src head.len
  have shared (r:Reg) (hr:SignHtSeedHead.holds r) : v.getReg r=s.getReg r :=by
    apply (copy.frame.regs r ?_).trans (head.regs r hr)
    cases r <;> first | (unfold SignHtSeedCopy.held;decide) | exact False.elim (absurd hr (by unfold SignHtSeedHead.holds;decide))
  have old (a:Word) (ha:a.toNat<src ∨ src+64≤a.toNat) : v.getMem a=s.getMem a :=by
    apply (copy.frame.mem a ?_).trans (head.frame a ha)
    constructor <;> intro eq <;> subst a <;> revert ha <;> decide
  let a:=answer i q
  let t:=writeHash v a
  have call:fetch Images.signImage v=some (.base .ECALL):=by unfold fetch;rw [copy.pc];rfl
  have valid:hashArgumentsValid v=true:=by unfold hashArgumentsValid;rw [copy.src,copy.size,copy.dst];decide
  have hash:Trace Images.signImage answer i v 1 (ORACLE_QUERY_RISCV_CYCLES*1) 1 1 t :=
    Trace.oneHash call copy.svc valid (seed_packet s v sk layer l d tree head copy) (show 0<6 by decide)
  have ks:SignHtSeedHead.prep.res.steps≤46:=by decide +kernel
  have cs:SignHtSeedHead.prep.res.cycles≤46:=by decide +kernel
  have mem:=writeHash_words v a (BitVec.ofNat 64 dst) copy.dst
  have pc:t.pc=0x2468 :=by change v.pc+4=_;rw [copy.pc];rfl
  refine ⟨t,_,_,Trace.ordinary (hp.trans hc) hash,by omega,?_,pc,?_,?_,?_,by rw [mem];rfl,by rw [mem];rfl,by rw [mem];rfl⟩
  · change SignHtSeedHead.prep.res.cycles+c+130≤291;omega
  · exact (copy.frame.regs .x18 (by unfold SignHtSeedCopy.held;decide)).trans head.addr
  · intro r hr;exact shared r hr
  · intro u rng
    apply (writeHash_frame_outside _ _ _ _ copy.dst (by decide) ?_).trans (old _ rng.1)
    change u.toNat<dst ∨ dst+24<u.toNat
    have:=rng.2;omega
end ShrincsGolfCandidate.Sparse2928.SignHtSeedDraw
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtSeedDraw.run

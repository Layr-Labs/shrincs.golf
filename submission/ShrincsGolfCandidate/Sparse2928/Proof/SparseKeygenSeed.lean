import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenLoopFrame
namespace ShrincsGolfCandidate.Sparse2928.KeygenSeed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open KeygenChain
set_option maxHeartbeats 850000
set_option maxRecDepth 14000

def entry := pin (pin (pin (pin SymState.init .x2 sp) .x21 0) .x24 (BitVec.ofNat 64 src)) .x25 0xfffd08
shrincs_block load := pathRun {} Images.keygenImage 0x1404 33 0x13a4 entry
shrincs_block test := pathRun {} Images.keygenImage 0x1418 1 0x1404 (pin SymState.init .x15 0)

structure Input (s : MachineState) (leaf digit : Nat) : Prop where
  pc : s.pc=0x13a0
  svc : s.getReg .x5=0
  buf : s.getReg .x10=BitVec.ofNat 64 src
  len : s.getReg .x11=64
  dest : s.getReg .x12=BitVec.ofNat 64 dst
  stack : s.getReg .x2=sp
  save : s.getReg .x21=0
  req : s.getReg .x24=BitVec.ofNat 64 src
  pad : s.getReg .x25=0xfffd08
  one : s.getReg .x8=1
  adr : s.getReg .x19=0
  head : s.getReg .x18=KeygenLoop.base leaf digit 0
  steps : s.getReg .x23=70
  null : s.getMem 0xff9a50=0

private theorem hashPC (s : MachineState) (pc : s.pc=0x13a0) : fetch Images.keygenImage s=some (.base .ECALL) := by
  unfold fetch;rw [pc];rfl

private theorem highBit (a : BitVec 256) :
    LoadKind.bu.fromWord (a.extractLsb' 128 64) 0 &&& 1=topBit64 (loNode129 a).2.2 := by
  apply BitVec.eq_of_toNat_eq
  simp only [LoadKind.fromWord,extractByte,loNode129,topBit64,BitVec.toNat_and,
    BitVec.toNat_ofNat,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.extractLsb'_toNat]
  simp [BitVec.truncate,BitVec.zeroExtend,Nat.and_one_is_mod]
  omega

def post (s : MachineState) (a : BitVec 256) := test.res.toState (load.res.toState (writeHash s a))

theorem seed (answer : Tape) (i : Nat) (s : MachineState) (sk : SecretKey) (leaf digit : Nat)
    (h : Input s leaf digit) (pkt : hashInput s=Frames.seedRequest (Frames.seed sk) 0 3 leaf digit 0) :
    let q:=Frames.seedRequest (Frames.seed sk) 0 3 leaf digit 0
    let a:=answer i q
    let t:=post s a
    ∃ k c,Trace Images.keygenImage answer i s k c 1 1 t ∧ k≤35 ∧ c≤165 ∧
      KeygenLoop.State t leaf digit 0 70 (loNode129 a) := by
  intro q a t
  let u:=writeHash s a
  have valid : hashArgumentsValid s=true := by unfold hashArgumentsValid;rw [h.buf,h.len,h.dest];decide +kernel
  have hash : Trace Images.keygenImage answer i s 1 (ORACLE_QUERY_RISCV_CYCLES*1) 1 1 u :=
    Trace.oneHash (hashPC s h.pc) h.svc valid pkt (show 0<6 by decide)
  have hpc : u.pc=0x13a4 := by change s.pc+4=_;rw [h.pc];rfl
  have rd := path_steps load (s:=u) trivial
    (pin_entry (pin_entry (pin_entry (pin_entry (init_entry u hpc) h.stack) h.save) h.req) h.pad)
  have bits:=writeHash_words s a (BitVec.ofNat 64 dst) h.dest
  have lo : u.getMem 0xfffea8=a.extractLsb' 0 64 := by rw [bits];rfl
  have hi : u.getMem 0xfffeb0=a.extractLsb' 64 64 := by rw [bits];rfl
  have top : u.getMem 0xfffeb8=a.extractLsb' 128 64 := by rw [bits];rfl
  have zero : u.getMem 0xff9a50=0 := (writeHash_frame_outside s a _ (BitVec.ofNat 64 dst) h.dest (by decide) (Or.inl (by decide))).trans h.null
  let v:=load.res.toState u
  have vzero : v.getReg .x15=0 := by
    change (u.getMem 0xff9a50 &&& _)=0
    rw [zero];apply BitVec.zero_and
  have br:=path_steps test (s:=v) trivial (pin_entry (init_entry v (show v.pc=0x1404 by rfl)) vzero)
  refine ⟨_,_,hash.trans (Trace.ofSteps (rd.trans br)),by decide +kernel,by decide +kernel,
    ⟨rfl,rfl,rfl,rfl,h.one,h.head,h.steps,lo,hi,?_,h.adr,rfl,rfl,rfl,rfl⟩⟩
  change (LoadKind.bu.fromWord (u.getMem 0xfffeb8) 0 &&& 1)=_;rw [top,highBit]

end ShrincsGolfCandidate.Sparse2928.KeygenSeed
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenSeed.seed

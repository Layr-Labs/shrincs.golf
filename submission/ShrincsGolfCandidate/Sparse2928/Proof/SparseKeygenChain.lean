import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenLeaf
namespace ShrincsGolfCandidate.Sparse2928.KeygenChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests
set_option maxHeartbeats 650000
set_option maxRecDepth 12000

abbrev src : Nat := KeygenLeaf.src
abbrev dst : Nat := KeygenLeaf.dst
abbrev sp : Word := KeygenLeaf.sp
def before := pin (pin SymState.init .x2 sp) .x24 (BitVec.ofNat 64 src)
def after := pin (pin (pin SymState.init .x24 (BitVec.ofNat 64 src)) .x15 0) .x8 1
shrincs_block call := pathRun {} Images.keygenImage 0 14 0x141c before
shrincs_block load := pathRun {} Images.keygenImage 0x1418 11 0x1454 after

structure Input (s : MachineState) (leaf digit step : Nat) (x : Node129) : Prop where
  pc : s.pc=0x141c
  stack : s.getReg .x2=sp
  buf : s.getReg .x24=BitVec.ofNat 64 src
  save : s.getReg .x15=0
  increment : s.getReg .x8=1
  header : s.getReg .x18+(s.getReg .x12 <<< 40)=Frames.header (Frames.base 0 0 3 leaf digit step) (topBit64 x.2.2)
  low : s.getReg .x10=x.1
  high : s.getReg .x11=x.2.1
  address : s.getMem 0xfffcf0=0
  z4 : s.getMem 0xfffd08=0
  z5 : s.getMem 0xfffd10=0
  z6 : s.getMem 0xfffd18=0
  z7 : s.getMem 0xfffd20=0

theorem issued (s : MachineState) (leaf digit step : Nat) (x : Node129) (h : Input s leaf digit step x) :
    let t:=call.res.toState s
    Steps Images.keygenImage s call.res.steps call.res.cycles t ∧
    fetch Images.keygenImage t=some (.base .ECALL) ∧ t.getReg .x5=0 ∧
    hashArgumentsValid t=true ∧ hashInput t=Frames.stepRequest 0 3 leaf digit step 0 x ∧ t.getReg .x12=BitVec.ofNat 64 dst := by
  intro t
  have run:=path_steps call (s:=s) trivial (pin_entry (pin_entry (init_entry s h.pc) h.stack) h.buf)
  have inbuf : t.getReg .x10=BitVec.ofNat 64 src := rfl
  have sz : t.getReg .x11=64 := rfl
  have dest : t.getReg .x12=BitVec.ofNat 64 dst := rfl
  refine ⟨run,path_ecall call trivial rfl,rfl,?_,?_,dest⟩
  · unfold hashArgumentsValid;rw [sz,inbuf,dest];decide
  · rw [hashInput_words t src 0 inbuf sz (by decide) (by decide)]
    unfold Frames.stepRequest qBlock1 packWords
    apply congrArg (fun v => (⟨0,BitVec.ofNat 512 v⟩ : Query))
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (fun w : Word => w.toNat*2^(64*j.val))
    fin_cases j
    · exact h.header
    · exact h.address
    · exact h.low
    · exact h.high
    · exact h.z4
    · exact h.z5
    · exact h.z6
    · exact h.z7

private theorem top_word (a : BitVec 256) :
    (a.extractLsb' 128 64 &&& 1)=topBit64 (a.extractLsb' 128 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and,BitVec.extractLsb'_toNat,topBit64,BitVec.toNat_ofNat]
  simp [Nat.and_one_is_mod,Nat.mod_mod_of_dvd]
  omega

def stateAfter (s : MachineState) (answer : BitVec 256) : MachineState :=
  load.res.toState (writeHash (call.res.toState s) answer)

theorem concrete (answer : Tape) (i : Nat) (s : MachineState) (leaf digit step : Nat) (x : Node129)
    (h : Input s leaf digit step x) :
    let q:=Frames.stepRequest 0 3 leaf digit step 0 x
    let a:=answer i q
    let t:=stateAfter s a
    ∃ k c, Trace Images.keygenImage answer i s k c 1 1 t ∧ k≤26 ∧ c≤175 ∧ t.pc=0x1418 ∧
      t.getReg .x10=a.extractLsb' 0 64 ∧ t.getReg .x11=a.extractLsb' 64 64 ∧
      t.getReg .x12=topBit64 (a.extractLsb' 128 1) ∧
      t.getReg .x18=s.getReg .x18+0x200000000 := by
  intro q a t
  obtain ⟨r,fetch,svc,v,inbuf,dstReg⟩:=issued s leaf digit step x h
  let u:=call.res.toState s
  let vstate:=writeHash u a
  have hash : Trace Images.keygenImage answer i u 1 (ORACLE_QUERY_RISCV_CYCLES*1) 1 1 vstate :=
    Trace.oneHash fetch svc v inbuf (show 0<6 by decide)
  have pc : vstate.pc=0x1454 := rfl
  have base : vstate.getReg .x24=BitVec.ofNat 64 src := rfl
  have save : vstate.getReg .x15=0 := h.save
  have inc : vstate.getReg .x8=1 := h.increment
  have loads := path_steps load (s:=vstate) trivial (pin_entry (pin_entry (pin_entry (init_entry vstate pc) base) save) inc)
  have lo : vstate.getMem 0xfffea8=a.extractLsb' 0 64 := by
    rw [writeHash_words u a (BitVec.ofNat 64 dst) dstReg];rfl
  have hi : vstate.getMem 0xfffeb0=a.extractLsb' 64 64 := by
    rw [writeHash_words u a (BitVec.ofNat 64 dst) dstReg];rfl
  have top : vstate.getMem 0xfffeb8=a.extractLsb' 128 64 := by
    rw [writeHash_words u a (BitVec.ofNat 64 dst) dstReg];rfl
  have all := (Trace.ordinary (answer:=answer) r hash).trans (Trace.ofSteps loads)
  refine ⟨_,_,all,by decide,by decide,rfl,lo,hi,?_,rfl⟩
  change vstate.getMem 0xfffeb8 &&& 1=_
  rw [top,top_word]

theorem run (answer : Tape) (i : Nat) (s : MachineState) (leaf digit step : Nat) (x : Node129)
    (h : Input s leaf digit step x) :
    let q:=Frames.stepRequest 0 3 leaf digit step 0 x
    let a:=answer i q
    ∃ k c t, Trace Images.keygenImage answer i s k c 1 1 t ∧ k≤26 ∧ c≤175 ∧ t.pc=0x1418 ∧
      t.getReg .x10=a.extractLsb' 0 64 ∧ t.getReg .x11=a.extractLsb' 64 64 ∧
      t.getReg .x12=topBit64 (a.extractLsb' 128 1) ∧
      t.getReg .x18=s.getReg .x18+0x200000000 := by
  intro q a
  obtain ⟨k,c,result⟩ := concrete answer i s leaf digit step x h
  exact ⟨k,c,stateAfter s a,result⟩

end ShrincsGolfCandidate.Sparse2928.KeygenChain
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenChain.run

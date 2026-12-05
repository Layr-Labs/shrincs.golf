import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestSeedWord
namespace ShrincsGolfCandidate.Sparse2928.SignForestSeedHead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignForestSeedWord KeygenSeedWord
set_option maxRecDepth 22000
set_option maxHeartbeats 850000
def initial:=pin (pin SymState.init .x2 sp) .x22 0xffdc98
shrincs_block prep:=pathRun {} Images.signImage 0x2e40 46 0x1a10 initial

def raw (s:MachineState):Word:=(s.getReg .x23 <<< (16:Nat))+s.getMem 0xffaa78
def first (s:MachineState):Nat→BitVec 8
  | 0=>1
  | 1=>(s.getMem 0xffaa70).truncate 8
  | n=>octet (raw s) n
def addressByte (s:MachineState) (n:Nat):BitVec 8:=(s.getMem (W (0xffaac8-8*n))).truncate 8
structure Input (s:MachineState) (sk:SecretKey) (row i:Nat) (a:Word):Prop where
  pc:s.pc=0x1a10
  sp_:s.getReg .x2=sp
  buf:s.getReg .x22=0xffdc98
  ind:s.getReg .x23=W i
  c0:s.getMem 0xffaa78=W (257+4096*row)
  c1:s.getMem 0xffaa70=W (1+16*row)
  bytes (n:Fin 8):(s.getMem (W (0xffaac8-8*n.val))).truncate 8=(a >>> (n.val*8)).truncate 8
  seed:s.getMem 0xffaa50=16
  low:s.getMem 16=(Frames.seed sk).1
  high:s.getMem 24=(Frames.seed sk).2

theorem raw_eq (s:MachineState) (sk:SecretKey) (r i:Nat) (a:Word) (hr:r<11) (hi:i<16) (h:Input s sk r i a) :
    raw s=SignForestSeedWord.base r i:= by
  unfold raw;rw [h.ind,h.c0,plus r i hr hi]

theorem compose (s:MachineState) (sk:SecretKey) (r i:Nat) (a:Word) (hr:r<11) (hi:i<16) (h:Input s sk r i a) :
    (prep.res.toState s).getMem 0xffdcb8=head r i := by
  change replaceHalfword (assemble (s.getMem 0xffdcb8) (first s) 6) 3 0=_
  rw [←tagged r i hr hi]
  let b:=SignForestSeedWord.base r i
  have h6:replaceHalfword (assemble (s.getMem 0xffdcb8) (first s) 6) 3 0 =
       assemble (s.getMem 0xffdcb8) (fun n=>if n<6 then first s n else 0) 8 := by
    generalize s.getMem 0xffdcb8=w
    change replaceHalfword (assemble w (first s) 6) 3 0 = replaceByte (replaceByte (assemble w (first s) 6) 6 0) 7 0
    generalize assemble w (first s) 6=v
    apply BitVec.eq_of_getLsbD_eq;intro k hk
    simp [replaceByte,replaceHalfword,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_not,hk]
    rw [Bool.and_assoc]
    exact congrArg (fun z : Bool => v[k] && z) (show (281474976710655 : Word)[k] = ((18374967954648334335 : Word)[k] && (72057594037927935 : Word)[k]) from (by rw [←BitVec.getElem_and]; rfl))
  rw [h6];apply equal_word
  intro n hn;by_cases low:n<6
  · rw [if_pos low];interval_cases n
    · exact (byte0 r i hr hi).symm
    · exact (congrArg (fun w : Word=>w.truncate 8) h.c1).trans (byte1 r i hr hi).symm
    all_goals unfold first;rw [raw_eq s sk r i a hr hi h];rfl
  · rw [if_neg low,last0 r i n hr hi (by omega)]

theorem address (s:MachineState) (sk:SecretKey) (r i:Nat) (a:Word) (h:Input s sk r i a) :
    (prep.res.toState s).getMem 0xffdcc0=a:=by
  change assemble (s.getMem 0xffdcc0) (addressByte s) 8=a
  apply equal_word
  intro n hn
  exact h.bytes ⟨n,hn⟩

def held (r:Reg):= r∈[Reg.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x27]
structure Out (s t:MachineState) (sk:SecretKey) (row i:Nat) (a:Word):Prop where
  pc:t.pc=0x2e40
  ret:t.getReg .x1=0x1ac0
  target:t.getReg .x10=0xffdcc8
  src_:t.getReg .x11=16
  len:t.getReg .x12=16
  q:t.getReg .x26=W i <<< (16:Nat)
  packet (j:Fin 8):t.getMem (W (src+8*j.val))=![head row i,a,0,0,0,0,0,0] j
  key0:t.getMem 16=(Frames.seed sk).1
  key1:t.getMem 24=(Frames.seed sk).2
  regs (r:Reg) (hr:held r):t.getReg r=s.getReg r
  frame (ad:Word) (h:ad.toNat<src ∨ src+64≤ad.toNat):t.getMem ad=s.getMem ad

theorem run (s:MachineState) (sk:SecretKey) (row i:Nat) (a:Word) (hr:row<11) (hi:i<16) (h:Input s sk row i a) :
    ∃ t,Steps Images.signImage s prep.res.steps prep.res.cycles t ∧ Out s t sk row i a:=by
  refine ⟨_,path_steps prep (s:=s) trivial (pin_entry (pin_entry (init_entry s h.pc) h.sp_) h.buf),
    rfl,rfl,rfl,h.seed,rfl,?_,?_,h.low,h.high,?_,?_⟩
  · exact congrArg (fun w:Word=>w <<< (16:Nat)) h.ind
  · intro j;fin_cases j
    · exact compose s sk row i a hr hi h
    · exact address s sk row i a h
    all_goals rfl
  · intro r keep; simp [held] at keep
    rcases keep with hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk|hk <;> subst r
    · exact h.sp_.symm
    all_goals first | exact h.buf.symm | rfl
  · intro ad out;exact result_frame_outside_constants prep.res s src (src+64) ad out (by decide +kernel)
end ShrincsGolfCandidate.Sparse2928.SignForestSeedHead
#print axioms ShrincsGolfCandidate.Sparse2928.SignForestSeedHead.run

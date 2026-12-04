import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenSeedWord
namespace ShrincsGolfCandidate.Sparse2928.KeygenSeedHead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open KeygenChain KeygenSeedWord
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

def entry := pin (pin (pin SymState.init .x2 sp) .x22 0xfffcf8) .x24 (BitVec.ofNat 64 src)
shrincs_block prep := pathRun {} Images.keygenImage 0x16dc 46 0x12d8 entry

def raw (s : MachineState) := (s.getReg .x20 <<< 28)+s.getReg .x9
def first (s : MachineState) (n : Nat) : BitVec 8 :=
  match n with
  | 0 => (s.getReg .x8).truncate 8
  | 1 => (s.getMem 0xff9a90).truncate 8
  | 2 => (s.getReg .x26).truncate 8
  | n => ((raw s) >>> (n*8)).truncate 8
def second (s : MachineState) (n : Nat) : BitVec 8 :=
  match n with
  | 0 => (s.getReg .x19).truncate 8
  | n => (s.getMem (BitVec.ofNat 64 (0xff9a90-8*n))).truncate 8

structure Input (s : MachineState) (sk : SecretKey) (leaf digit : Nat) : Prop where
  pc : s.pc=0x12d8
  stack : s.getReg .x2=sp
  sub : s.getReg .x22=0xfffcf8
  buf : s.getReg .x24=BitVec.ofNat 64 src
  core : s.getReg .x9=BitVec.ofNat 64 (12288+65536*leaf)
  digitReg : s.getReg .x20=BitVec.ofNat 64 digit
  leafReg : s.getReg .x26=BitVec.ofNat 64 leaf
  one : s.getReg .x8=1
  tree : s.getReg .x19=0
  layer : s.getMem 0xff9a90=48
  treeBytes (j : Fin 7) : s.getMem (BitVec.ofNat 64 (0xff9a88-8*j.val))=0
  secret : s.getMem 0xff9a98=16
  low : s.getMem 16=(Frames.seed sk).1
  high : s.getMem 24=(Frames.seed sk).2

theorem put_header (s : MachineState) (sk : SecretKey) (l d : Nat) (hl : l<256) (hd : d<20) (h : Input s sk l d) :
    (prep.res.toState s).getMem 0xfffce8=header l d := by
  change assemble (s.getMem 0xfffce8) (first s) 8=_
  apply equal_word
  intro j hj
  apply Eq.trans _ (encoded l d j hl hd hj)
  have a : raw s=addr l d := by unfold raw;rw [h.digitReg,h.core,index _ _ hl hd]
  interval_cases j <;> simp only [first,expectedByte,a,h.one,h.layer,h.leafReg]
  all_goals first | rfl | (apply BitVec.eq_of_toNat_eq;simp [BitVec.truncate,BitVec.toNat_setWidth] <;> omega)

theorem put_tree (s : MachineState) (sk : SecretKey) (l d : Nat) (h : Input s sk l d) :
    (prep.res.toState s).getMem 0xfffcf0=0 := by
  change assemble (s.getMem 0xfffcf0) (second s) 8=_
  apply equal_word
  intro j hj
  interval_cases j
  · change (s.getReg .x19).truncate 8=_;rw [h.tree];rfl
  · change (s.getMem 0xff9a88).truncate 8=_;exact (congrArg (fun w : Word=>w.truncate 8) (h.treeBytes 0)).trans rfl
  · change (s.getMem 0xff9a80).truncate 8=_;exact (congrArg (fun w : Word=>w.truncate 8) (h.treeBytes 1)).trans rfl
  · change (s.getMem 0xff9a78).truncate 8=_;exact (congrArg (fun w : Word=>w.truncate 8) (h.treeBytes 2)).trans rfl
  · change (s.getMem 0xff9a70).truncate 8=_;exact (congrArg (fun w : Word=>w.truncate 8) (h.treeBytes 3)).trans rfl
  · change (s.getMem 0xff9a68).truncate 8=_;exact (congrArg (fun w : Word=>w.truncate 8) (h.treeBytes 4)).trans rfl
  · change (s.getMem 0xff9a60).truncate 8=_;exact (congrArg (fun w : Word=>w.truncate 8) (h.treeBytes 5)).trans rfl
  · change (s.getMem 0xff9a58).truncate 8=_;exact (congrArg (fun w : Word=>w.truncate 8) (h.treeBytes 6)).trans rfl

def holds (r : Reg) := r∈[Reg.x2,.x8,.x9,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

structure Output (s t : MachineState) (sk : SecretKey) (l d : Nat) : Prop where
  pc : t.pc=0x16dc
  ra : t.getReg .x1=0x1380
  dst : t.getReg .x10=0xfffcf8
  src : t.getReg .x11=16
  len : t.getReg .x12=16
  addr : t.getReg .x18=KeygenLoop.base l d 0
  words (j : Fin 8) : t.getMem (BitVec.ofNat 64 (0xfffce8+8*j.val))=![header l d,0,0,0,0,0,0,0] j
  low : t.getMem 16=(Frames.seed sk).1
  high : t.getMem 24=(Frames.seed sk).2
  frame (a : Word) (outside : a.toNat<0xfffce8 ∨ 0xfffd28≤a.toNat) : t.getMem a=s.getMem a
  regs (r : Reg) (keep : holds r) : t.getReg r=s.getReg r

theorem run (s : MachineState) (sk : SecretKey) (l d : Nat) (hl : l<256) (hd : d<20) (h : Input s sk l d) :
    ∃ t,Steps Images.keygenImage s prep.res.steps prep.res.cycles t ∧ Output s t sk l d := by
  refine ⟨_,path_steps prep (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s h.pc) h.stack) h.sub) h.buf),
    rfl,rfl,rfl,h.secret,rfl,?_,?_,h.low,h.high,?_,?_⟩
  · change raw s=_
    unfold raw;rw [h.digitReg,h.core,index _ _ hl hd];rfl
  · intro j;fin_cases j
    · exact put_header s sk l d hl hd h
    · exact put_tree s sk l d h
    all_goals rfl
  · intro a ha;exact result_frame_outside_constants prep.res s 0xfffce8 0xfffd28 a ha (by decide +kernel)
  · intro r keep
    cases r <;> first | exact h.stack.symm | exact h.buf.symm | exact h.sub.symm | rfl | exact False.elim (absurd keep (by unfold holds;decide))
end ShrincsGolfCandidate.Sparse2928.KeygenSeedHead
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenSeedHead.run

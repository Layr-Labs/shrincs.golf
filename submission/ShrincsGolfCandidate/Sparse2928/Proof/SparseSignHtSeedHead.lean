import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtSeedWord
namespace ShrincsGolfCandidate.Sparse2928.SignHtSeedHead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open SignHtWalk SignHtSeedWord
open KeygenSeedWord (assemble equal_word)
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

def entry := pin (pin (pin SymState.init .x2 sp) .x22 0xffdca8) .x24 (BitVec.ofNat 64 src)
shrincs_block prep := pathRun {} Images.signImage 0x2e40 46 0x2380 entry

def raw (s : MachineState) := (s.getReg .x20 <<< 28)+s.getReg .x9
def first (s : MachineState) (n : Nat) : BitVec 8 :=
  match n with
  | 0 => (s.getReg .x8).truncate 8
  | 1 => (s.getMem 0xff7a40).truncate 8
  | 2 => (s.getReg .x26).truncate 8
  | n => ((raw s) >>> (n*8)).truncate 8
def second (s : MachineState) (n : Nat) : BitVec 8 :=
  match n with
  | 0 => (s.getReg .x19).truncate 8
  | n => (s.getMem (BitVec.ofNat 64 (0xff7a40-8*n))).truncate 8

structure Input (s : MachineState) (sk : SecretKey) (l leaf digit : Nat) (tree : Word) : Prop where
  pc : s.pc=0x2380
  stack : s.getReg .x2=sp
  sub : s.getReg .x22=0xffdca8
  buf : s.getReg .x24=BitVec.ofNat 64 src
  core : s.getReg .x9=BitVec.ofNat 64 (4096*l+65536*leaf)
  digitReg : s.getReg .x20=BitVec.ofNat 64 digit
  leafReg : s.getReg .x26=BitVec.ofNat 64 leaf
  one : s.getReg .x8=1
  address : s.getReg .x19=tree
  layer : s.getMem 0xff7a40=BitVec.ofNat 64 (16*l)
  treeBytes (j : Fin 7) : s.getMem (BitVec.ofNat 64 (0xff7a38-8*j.val))=tree >>> (8*(j.val+1))
  secret : s.getMem 0xff7a48=16
  low : s.getMem 16=(Frames.seed sk).1
  high : s.getMem 24=(Frames.seed sk).2

theorem put_header (s : MachineState) (sk : SecretKey) (layer l d : Nat) (tree : Word) (hs : layer<4) (hl : l<1024) (hd : d<22) (h : Input s sk layer l d tree) :
    (prep.res.toState s).getMem 0xffdc98=header layer l d := by
  change assemble (s.getMem 0xffdc98) (first s) 8=_
  apply equal_word
  intro j hj
  apply Eq.trans _ (encoded layer l d j hs hl hd hj)
  have a : raw s=addr layer l d := by unfold raw;rw [h.digitReg,h.core,index _ _ _ hs hl hd]
  interval_cases j <;> simp only [first,expectedByte,a,h.one,h.layer,h.leafReg]
  all_goals first | rfl | (apply BitVec.eq_of_toNat_eq;simp [BitVec.truncate,BitVec.toNat_setWidth] <;> omega)

theorem put_tree (s : MachineState) (sk : SecretKey) (layer l d : Nat) (tree : Word) (h : Input s sk layer l d tree) :
    (prep.res.toState s).getMem 0xffdca0=tree := by
  change assemble (s.getMem 0xffdca0) (second s) 8=_
  apply equal_word
  intro j hj
  interval_cases j
  · change (s.getReg .x19).truncate 8=_;rw [h.address];rfl
  · exact (congrArg (fun w : Word=>w.truncate 8) (h.treeBytes 0)).trans rfl
  · exact (congrArg (fun w : Word=>w.truncate 8) (h.treeBytes 1)).trans rfl
  · exact (congrArg (fun w : Word=>w.truncate 8) (h.treeBytes 2)).trans rfl
  · exact (congrArg (fun w : Word=>w.truncate 8) (h.treeBytes 3)).trans rfl
  · exact (congrArg (fun w : Word=>w.truncate 8) (h.treeBytes 4)).trans rfl
  · exact (congrArg (fun w : Word=>w.truncate 8) (h.treeBytes 5)).trans rfl
  · exact (congrArg (fun w : Word=>w.truncate 8) (h.treeBytes 6)).trans rfl

def holds (r : Reg) := r∈[Reg.x2,.x8,.x9,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

structure Output (s t : MachineState) (sk : SecretKey) (layer l d : Nat) (tree : Word) : Prop where
  pc : t.pc=0x2e40
  ra : t.getReg .x1=0x2424
  dst : t.getReg .x10=0xffdca8
  src : t.getReg .x11=16
  len : t.getReg .x12=16
  addr : t.getReg .x18=VerifyUpperChain.base layer l d 0
  words (j : Fin 8) : t.getMem (BitVec.ofNat 64 (0xffdc98+8*j.val))=![header layer l d,tree,0,0,0,0,0,0] j
  low : t.getMem 16=(Frames.seed sk).1
  high : t.getMem 24=(Frames.seed sk).2
  frame (a : Word) (outside : a.toNat<0xffdc98 ∨ 0xffdcd8≤a.toNat) : t.getMem a=s.getMem a
  regs (r : Reg) (keep : holds r) : t.getReg r=s.getReg r

theorem run (s : MachineState) (sk : SecretKey) (layer l d : Nat) (tree : Word) (hs : layer<4) (hl : l<1024) (hd : d<22) (h : Input s sk layer l d tree) :
    ∃ t,Steps Images.signImage s prep.res.steps prep.res.cycles t ∧ Output s t sk layer l d tree := by
  refine ⟨_,path_steps prep (s:=s) trivial (pin_entry (pin_entry (pin_entry (init_entry s h.pc) h.stack) h.sub) h.buf),
    rfl,rfl,rfl,h.secret,rfl,?_,?_,h.low,h.high,?_,?_⟩
  · change raw s=_
    unfold raw;rw [h.digitReg,h.core,index _ _ _ hs hl hd];rfl
  · intro j;fin_cases j
    · exact put_header s sk layer l d tree hs hl hd h
    · exact put_tree s sk layer l d tree h
    all_goals rfl
  · intro a ha;exact result_frame_outside_constants prep.res s 0xffdc98 0xffdcd8 a ha (by decide +kernel)
  · intro r keep
    cases r <;> first | exact h.stack.symm | exact h.buf.symm | exact h.sub.symm | rfl | exact False.elim (absurd keep (by unfold holds;decide))
end ShrincsGolfCandidate.Sparse2928.SignHtSeedHead
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtSeedHead.run

import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperChain
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyUpperBlocks
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

theorem branch_expr : resume.res.pc=E.ite .ne (.bin (.w .add) (.reg .x28)
    (.c 0xffffffffffffffff)) (.c 0) (.c 0x1dc4) (.c 0x1e08) := by rfl

theorem branch (s : MachineState) : (resume.res.toState s).pc =
    if CmpOp.ne.eval (BinOp.eval (.w .add) (s.getReg .x28) 0xffffffffffffffff) 0 then 0x1dc4 else 0x1e08 := by
  change resume.res.pc.eval s=_
  rw [branch_expr];rfl

theorem minus1 (n : Fin 71) : BinOp.eval (.w .add) (BitVec.ofNat 64 (n.val+1)) 0xffffffffffffffff=BitVec.ofNat 64 n.val :=
  by revert n;decide +kernel

theorem nozero (n : Fin 71) : CmpOp.ne.eval (BitVec.ofNat 64 n.val) 0=decide (n.val≠0) := by
  revert n;decide +kernel

def chainOn (answers : Tape) (idx l i j : Nat) (addr : Word) (k : Nat) (x : Node129) : Nat → Node129
  | 0=>x
  | n+1=>let a:=answers idx (Frames.stepRequest 0 l i j k addr x)
         chainOn answers (idx+1) l i j addr (k+1) (loNode129 a) n

theorem one (answers : Tape) (idx : Nat) (s : MachineState) (l i j k n : Nat) (addr : Word)
    (x : Node129) (h : State s l i j k (n+1) addr x) (pc : s.pc=0x1dc4)
    (hl : l<4) (hi : i<1024) (hj : j<22) (endAt : k+n+1≤70) :
    let q:=Frames.stepRequest 0 l i j k addr x
    let a:=answers idx q
    let t:=stateAfter s a
    Trace Images.verifyImage answers idx s 17 146 1 1 t ∧
      t.pc=(if n=0 then 0x1e08 else 0x1dc4) ∧ State t l i j (k+1) n addr (loNode129 a) ∧ Frame s t := by
  intro q a t
  obtain ⟨pre,hf,hs,srcR,szR,dstR⟩:=issued s pc h.stack
  obtain ⟨valid,query⟩:=image_query s l i j k (n+1) addr x h hl hi hj (by omega)
  let u:=prepare.res.toState s
  let v:=writeHash u a
  have mid : Trace Images.verifyImage answers idx u 1 (ORACLE_QUERY_RISCV_CYCLES*1) 1 1 v :=
    Trace.oneHash hf hs valid query (show 0<6 by decide)
  have vp : v.pc=0x1dec := by rfl
  have spV : v.getReg .x2=sp := by rfl
  have cnt : v.getReg .x28=s.getReg .x28 := by rfl
  have head : t.getReg .x29=s.getReg .x29+s.getReg .x6 := by rfl
  have decr : t.getReg .x28=BinOp.eval (.w .add) (s.getReg .x28) 0xffffffffffffffff := by rfl
  have out := after v vp spV
  have tr := (Trace.ordinary pre mid).trans (Trace.ofSteps out)
  have rm:=round_frame s a h.stack
  have limit : n<71:=by omega
  have d := minus1 ⟨n,limit⟩
  have T : t.pc=(if n=0 then 0x1e08 else 0x1dc4) := by
    change (resume.res.toState v).pc=_
    rw [branch,cnt,h.countWord,d,nozero ⟨n,limit⟩]
    by_cases nz:n=0 <;> simp [nz]
  have pm : t.getMem 0xffe860=s.getMem 0xffe860 := by
    have unchanged : t.getMem 0xffe860=(writeHash u a).getMem 0xffe860 := by rfl
    rw [unchanged]
    rw [writeHash_frame_outside u a 0xffe860 (BitVec.ofNat 64 dst) dstR (by decide) (by decide)]
    rfl
  have ops:=outputs s a
  refine ⟨tr,T,⟨rm.regs .x2 (by decide) |>.trans h.stack,
    (rm.regs .x6 (by decide)).trans h.stride,?_,?_,ops.1,ops.2.1,ops.2.2,pm.trans h.address,
    (rm.mem _ (by decide) (by decide)).trans h.zero4,(rm.mem _ (by decide) (by decide)).trans h.zero5,
    (rm.mem _ (by decide) (by decide)).trans h.zero6,(rm.mem _ (by decide) (by decide)).trans h.zero7⟩,rm⟩
  · rw [head,h.headerWord,h.stride,advance]
  · rw [decr,h.countWord,d]

theorem walk (answers : Tape) (idx : Nat) (s : MachineState) (l i j k n : Nat) (addr : Word)
    (x : Node129) (h : State s l i j k (n+1) addr x) (pc : s.pc=0x1dc4)
    (hl : l<4) (hi : i<1024) (hj : j<22) (endAt : k+n+1≤70) :
    ∃ t, Trace Images.verifyImage answers idx s (17*(n+1)) (146*(n+1)) (n+1) (n+1) t ∧ t.pc=0x1e08 ∧
      State t l i j (k+(n+1)) 0 addr (chainOn answers idx l i j addr k x (n+1)) ∧ Frame s t := by
  induction n generalizing idx s k x with
  | zero =>
    obtain ⟨rt,p,fin,fr⟩:=one answers idx s l i j k 0 addr x h pc hl hi hj endAt
    exact ⟨_,rt,p,fin,fr⟩
  | succ n ih =>
    obtain ⟨rt,p,mid,fr⟩:=one answers idx s l i j k (n+1) addr x h pc hl hi hj endAt
    have p' : _ := p
    simp only [Nat.succ_ne_zero,if_false] at p'
    obtain ⟨t,rest,done,fin,rfr⟩:=ih (idx+1) _ (k+1) _ mid p' (by omega)
    refine ⟨t,?_,done,?_,fr.trans rfr⟩
    · convert rt.trans rest using 1 <;> omega
    · rw [show k+(n+1+1)=k+1+(n+1) by omega];exact fin

end ShrincsGolfCandidate.Sparse2928.VerifyUpperChain
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperChain.walk

import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestDigitView
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestGuard
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestEdge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks
set_option maxRecDepth 16000
set_option maxHeartbeats 550000
abbrev wn (x : Nat) := BitVec.ofNat 64 x
shrincs_block branch := symRunAux {} (Images.verifyCode.drop 538) 0x1868 1 SymState.init
shrincs_block warm := symRunAux {} (Images.verifyCode.drop 539) 0x186c 6 SymState.init

structure Input (s : MachineState) (l i j cap d : Nat) (a : Word) (x : Node129) : Prop where
  pc : s.pc=0x1868
  spReady : s.getReg .x2=sp
  stride : s.getReg .x17=0x200000000
  digit : s.getReg .x14=wn d
  ceiling : s.getReg .x5=wn cap
  header0 : s.getReg .x23=wn (768+4096*l)
  hdrIdx : s.getReg .x29=wn (65536*i)
  level : s.getReg .x24=wn j
  address : s.getMem 0xffe850=a
  low : s.getReg .x10=x.1
  high : s.getReg .x11=x.2.1
  bit : s.getReg .x12=topBit64 x.2.2
  z4 : s.getMem 0xffe868=0
  z5 : s.getMem 0xffe870=0
  z6 : s.getMem 0xffe878=0
  z7 : s.getMem 0xffe880=0

def setup (s : MachineState) := warm.res.toState (branch.res.toState s)

theorem shifted (n b : Nat) : wn n <<< b = wn (2^b*n) := by
  rw [Nat.mul_comm]
  apply BitVec.eq_of_toNat_eq
  simp [wn,Nat.shiftLeft_eq,Nat.mul_mod]

theorem subtract (cap d : Fin 12) (limit:d.val≤cap.val) :
    BinOp.eval (.w .sub) (wn cap.val) (wn d.val)=wn (cap.val-d.val) := by
  revert cap d;decide +kernel

theorem prepared (s : MachineState) (l i j : Nat) (cap d : Fin 12) (a : Word) (x : Node129)
    (h:Input s l i j cap.val d.val a x) (limit:d.val≤cap.val) :
    VerifyForestChain.State .edge (setup s) l i j (cap.val-d.val) d.val a x := by
  refine ⟨h.spReady,h.stride,?_,h.digit,h.low,h.high,h.bit,h.address,h.z4,h.z5,h.z6,h.z7⟩
  change ((s.getReg .x23+(s.getReg .x24 <<< 28))+s.getReg .x29)+
    (BinOp.eval (.w .sub) (s.getReg .x5) (s.getReg .x14) <<< 33)=_
  rw [h.digit,h.ceiling,subtract cap d limit,h.header0,h.hdrIdx,h.level,shifted,shifted]
  unfold wn VerifyForestChain.base
  rw [←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_add]
  congr 1;omega

def keep (r : Reg) := VerifyForestChain.keeps .edge r && r != .x15
structure Frame (s t : MachineState) : Prop where
  regs : ∀ r,keep r=true→t.getReg r=s.getReg r
  mem : ∀ a:Word,(a.toNat<dst ∨ dst+32≤a.toNat) → (a.toNat<src ∨ src+32≤a.toNat) → t.getMem a=s.getMem a

theorem reach (ans : Tape) (n : Nat) (s : MachineState) (l i j : Nat) (cap d : Fin 12) (addr : Word) (x : Node129)
    (h:Input s l i j cap.val d.val addr x) (limit:d.val≤cap.val) (lc:l<11) (ic:i<16) (jc:j<5) :
    let y:=VerifyForestChain.chainOn ans n l i j addr (cap.val-d.val) x d.val
    ∃ t k c, Trace Images.verifyImage ans n s k c d.val d.val t ∧ k≤7+17*d.val ∧ c≤7+146*d.val ∧ t.pc=0x18c8 ∧
      t.getReg .x10=y.1 ∧ t.getReg .x11=y.2.1 ∧ t.getReg .x12=topBit64 y.2.2 ∧ Frame s t := by
  intro y
  let v:=branch.res.toState s
  have start:=block_steps branch (codeAt_drop Images.verifyImage 0x1868 538 rfl (by decide)) trivial (init_entry s h.pc)
  have beq : v.pc=if CmpOp.eq.eval (s.getReg .x14) 0 then 0x18c8 else 0x186c := rfl
  rw [h.digit] at beq
  have nz : ∀ d:Fin 12,CmpOp.eq.eval (wn d.val) 0=decide (d.val=0) := by decide +kernel
  rw [nz] at beq
  cases dv : d.val with
  | zero =>
    simp only [dv,decide_true,if_true] at beq
    have same : y=x := by simp only [y,dv,VerifyForestChain.chainOn]
    rw [same]
    exact ⟨_,_,_,Trace.ofSteps start,by decide,by decide,beq,h.low,h.high,h.bit,⟨fun r _=>by cases r <;> rfl,fun _ _ _=>rfl⟩⟩
  | succ z =>
    simp only [dv,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,if_false] at beq
    have initial:=block_steps warm (codeAt_drop Images.verifyImage 0x186c 539 rfl (by decide)) trivial (init_entry v beq)
    have ready:=prepared s l i j cap d addr x h limit
    rw [dv] at ready
    have cb:=cap.isLt
    obtain ⟨t,T,pc,vals,frame⟩:=VerifyForestChain.walk ans n .edge (setup s) l i j _ z addr x ready rfl lc ic jc (by omega)
    have sg : Frame s t := by
      refine ⟨?_,fun a b c=>(frame.mem a b c)⟩
      intro r hr
      have pre : (setup s).getReg r=s.getReg r := by cases r <;> first | cases (show false=true from hr) | rfl
      exact (frame.regs r (Bool.and_eq_true_iff.mp hr).1).trans pre
    have yEq : y=VerifyForestChain.chainOn ans n l i j addr (cap.val-(z+1)) x (z+1) := by simp only [y,dv]
    rw [yEq]
    have counts : branch.res.steps+warm.res.steps=7 ∧ branch.res.cycles+warm.res.cycles=7 := ⟨rfl,rfl⟩
    refine ⟨_,_,_,Trace.ordinary (start.trans initial) T,by omega,by omega,pc,vals.lowerWord,vals.upperWord,vals.topWord,sg⟩

end ShrincsGolfCandidate.Sparse2928.VerifyForestEdge
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestEdge.reach

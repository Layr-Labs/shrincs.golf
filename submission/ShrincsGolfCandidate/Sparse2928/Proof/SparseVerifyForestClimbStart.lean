import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRowEntry
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestClimb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestRows
open VerifyForestEdge (wn)
set_option maxRecDepth 13000
set_option maxHeartbeats 600000

def pins (j : Nat) := pin (pin SymState.init .x24 (wn (j+1))) .x26 3
shrincs_block level0 := pathRun {} Images.verifyImage 0x1a3c 5 0x1a28 (pins 0)
shrincs_block level1 := pathRun {} Images.verifyImage 0x1a3c 5 0x1a28 (pins 1)
shrincs_block level2 := pathRun {} Images.verifyImage 0x1a3c 5 0x1a28 (pins 2)
shrincs_block level3 := pathRun {} Images.verifyImage 0x1a3c 5 0x1a28 (pins 3)
def level : Fin 4 → Result := ![level0.res,level1.res,level2.res,level3.res]
shrincs_block choose := symRunAux {} (Images.verifyCode.drop 655) 0x1a3c 1 SymState.init
shrincs_block six := symRunAux {} (Images.verifyCode.drop 656) 0x1a40 1 SymState.init
def chooser (j : Fin 4) (s : MachineState) := choose.res.toState ((level j).toState s)
def site (l : Fin 11) (j : Fin 4) (s : MachineState) :=
  if l.val<10 then six.res.toState (chooser j s) else chooser j s
def zeroPin:=pin pinned .x9 0xffe868
shrincs_block mine := pathRun {} Images.verifyImage 0x1a6c 10 0x1a44 zeroPin
def ready (l : Fin 11) (j : Fin 4) (s : MachineState) := mine.res.toState (site l j s)
def allowance (l : Fin 11) (j : Fin 4) : Fin 12 := ⟨count l j.val,by unfold count;split <;> first | decide | (split <;> decide)⟩
theorem positive (l : Fin 11) (j : Fin 4) : 0<(allowance l j).val := by revert l j;decide +kernel

structure Need (s : MachineState) (l : Fin 11) (j : Fin 4) (i : Fin 16) (addr : Word) (cur : Node129) : Prop where
  pc : s.pc=0x1a28
  stack : s.getReg .x2=sp
  zeros : s.getReg .x9=0xffe868
  addrWord : s.getReg .x1=addr
  stride : s.getReg .x17=0x200000000
  ten : s.getReg .x21=10
  base : s.getReg .x23=wn (768+4096*l.val)
  before : s.getReg .x24=wn (j.val+1)
  three : s.getReg .x26=3
  row : s.getReg .x27=wn l.val
  index : s.getReg .x28=wn i.val
  low : s.getReg .x30=cur.1
  hi : s.getReg .x29=cur.2.1
  bit : s.getReg .x31=topBit64 cur.2.2

theorem picked (s : MachineState) (l : Fin 11) (j : Fin 4) (pc:s.pc=0x1a28) (before:s.getReg .x24=wn (j.val+1))
    (three:s.getReg .x26=3) (layer:s.getReg .x27=wn l.val) (ten:s.getReg .x21=10) :
    ∃ k,Steps Images.verifyImage s k k (site l j s) ∧ k≤7 ∧
      (site l j s).pc=0x1a44 ∧ (site l j s).getReg .x15=wn (allowance l j).val := by
  have pinsEq : (pins j.val).toState s 0x1a28=s:=pin_entry (pin_entry (init_entry s pc) before) three
  have path : Steps Images.verifyImage s (level j).steps (level j).steps ((level j).toState s) := by
    fin_cases j
    · exact path_steps level0 trivial pinsEq
    · exact path_steps level1 trivial pinsEq
    · exact path_steps level2 trivial pinsEq
    · exact path_steps level3 trivial pinsEq
  let m:=(level j).toState s
  have select:=block_steps choose (codeAt_drop Images.verifyImage 0x1a3c 655 rfl (by decide)) trivial
    (init_entry m (by fin_cases j <;> rfl))
  have p : (chooser j s).pc=if CmpOp.eq.eval (s.getReg .x27) (s.getReg .x21) then 0x1a44 else 0x1a40 := by fin_cases j <;> rfl
  rw [layer,ten] at p
  have excl : ∀ ll:Fin 11,CmpOp.eq.eval (wn ll.val) 10=decide (¬ll.val<10) := by decide +kernel
  rw [excl] at p
  have b : (level j).steps≤5 := by fin_cases j <;> decide
  have k : choose.res.steps=1 ∧ six.res.steps=1 := ⟨rfl,rfl⟩
  by_cases lower:l.val<10
  · simp only [lower,not_true_eq_false,decide_false,Bool.false_eq_true,if_false] at p
    have low:=block_steps six (codeAt_drop Images.verifyImage 0x1a40 656 rfl (by decide)) trivial (init_entry _ p)
    have tr:=(path.trans select).trans low
    simp only [site,lower,if_true]
    refine ⟨(level j).steps+1+1,tr,by omega,rfl,?_⟩
    · skip
      change (6:Word)=wn (count l j.val)
      simp [count,lower]
  · simp only [lower,not_false_eq_true,decide_true,if_true] at p
    simp only [site,lower,if_false]
    refine ⟨_,path.trans select,by omega,p,?_⟩
    have cap : (chooser j s).getReg .x15=if j.val=3 then 11 else 7 := by fin_cases j <;> rfl
    rw [cap]
    change _=wn (count l j.val)
    simp [count,lower];split <;> rfl

theorem mine_steps (s : MachineState) (l : Fin 11) (j : Fin 4) (i : Fin 16) (a : Word) (x : Node129)
    (h:Need s l j i a x) :
    ∃ k,Steps Images.verifyImage s k k (ready l j s) ∧ k≤17 ∧ (ready l j s).pc=0x1a6c ∧
      VerifyForestChain.State .own (ready l j s) l.val i.val j.val 0 (allowance l j).val a x := by
  obtain ⟨k,pre,b,pc,cap⟩:=picked s l j h.pc h.before h.three h.row h.ten
  let m:=site l j s
  have frame (r:Reg) (ok : !([Reg.x15,.x18,.x24,.x26].contains r)=true) : m.getReg r=s.getReg r := by
    by_cases lower:l.val<10 <;> simp only [m,site,lower,if_true,if_false] <;> fin_cases j <;> cases r <;> first | cases (show false=true from ok) | rfl
  have zl : m.getReg .x9=0xffe868 := (frame _ (by decide)).trans h.zeros
  have spm : m.getReg .x2=sp := (frame _ (by decide)).trans h.stack
  have lno : m.getReg .x24=wn j.val := by by_cases lower:l.val<10 <;> simp only [m,site,lower,if_true,if_false] <;> fin_cases j <;> rfl
  have ws:=path_steps mine trivial (pin_entry (pin_entry (init_entry m pc) spm) zl)
  refine ⟨_,pre.trans ws,by have : mine.res.steps=10:=rfl;omega,rfl,⟨rfl,(frame _ (by decide)).trans h.stride,?_,cap,
    (frame _ (by decide)).trans h.low,(frame _ (by decide)).trans h.hi,(frame _ (by decide)).trans h.bit,
    (frame _ (by decide)).trans h.addrWord,rfl,rfl,rfl,rfl⟩⟩
  change ((m.getReg .x24 <<< 28)+m.getReg .x23)+(m.getReg .x28 <<< 16)=_
  rw [lno,(frame _ (by decide)).trans h.base,(frame _ (by decide)).trans h.index,VerifyForestEdge.shifted,VerifyForestEdge.shifted]
  unfold wn VerifyForestChain.base
  rw [←BitVec.ofNat_add,←BitVec.ofNat_add];congr 1;omega

end ShrincsGolfCandidate.Sparse2928.VerifyForestClimb
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestClimb.mine_steps

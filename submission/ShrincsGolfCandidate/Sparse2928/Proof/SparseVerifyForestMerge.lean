import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRowEntry
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestMerge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestRows
open VerifyForestEdge (wn)
set_option maxRecDepth 15000
set_option maxHeartbeats 600000
shrincs_block choose:=symRunAux {} (Images.verifyCode.drop 727) 0x1b5c 2 SymState.init
shrincs_block oddCode:=pathRun {} Images.verifyImage 0x19a4 3 0x1998 SymState.init
shrincs_block evenCode:=pathRun {} Images.verifyImage 0x19a4 7 0x1b64 SymState.init
shrincs_block back:=symRunAux {} (Images.verifyCode.drop 640) 0x1a00 10 pinned

def isOdd (i:Fin 16) := decide (i.val%2≠0)
def order (i : Fin 16) := if isOdd i then oddCode.res else evenCode.res
def picked (i : Fin 16) (s : MachineState) := (order i).toState (choose.res.toState s)
def beforeHash (i : Fin 16) (s : MachineState) := row.res.toState (picked i s)
def done (i : Fin 16) (s : MachineState) (a:BitVec 256) := back.res.toState (writeHash (beforeHash i s) a)
def left (i : Fin 16) (x y : Node129) := if isOdd i then y else x
def right (i : Fin 16) (x y : Node129) := if isOdd i then x else y

structure Need (s : MachineState) (l:Fin 11) (i:Fin 16) (j:Fin 4) (a:Word) (x y:Node129) : Prop where
  pc : s.pc=0x1b5c
  addr : s.getReg .x1=a
  stack : s.getReg .x2=sp
  mask : s.getReg .x7=0xffffffff
  one : s.getReg .x16=1
  previous : s.getReg .x18=wn (j.val+1)
  tag : s.getReg .x19=wn (1280+4096*l.val)
  shift : s.getReg .x20=wn (2^28*j.val)
  level : s.getReg .x24=wn j.val
  layer : s.getReg .x27=wn l.val
  index : s.getReg .x28=wn i.val
  xl : s.getReg .x30=x.1
  xh : s.getReg .x29=x.2.1
  xb : s.getReg .x31=topBit64 x.2.2
  yl : s.getReg .x11=y.1
  yh : s.getReg .x10=y.2.1
  yb : s.getReg .x12=topBit64 y.2.2

theorem parentIndexNat (i : Fin 16) : parentIndex (wn i.val)=wn (i.val/2) := by revert i;decide +kernel

theorem order_run (s : MachineState) (i:Fin 16) (pc:s.pc=0x1b5c) (idx:s.getReg .x28=wn i.val) :
    ∃ k,Steps Images.verifyImage s k k (picked i s) ∧ k≤9 ∧ (picked i s).pc=0x19a4 := by
  let m:=choose.res.toState s
  have tr:=block_steps choose (codeAt_drop Images.verifyImage 0x1b5c 727 rfl (by decide)) trivial (init_entry s pc)
  have c:m.pc=if CmpOp.ne.eval (s.getReg .x28 &&& 1) 0 then 0x1998 else 0x1b64 := rfl
  have p:∀ k:Fin 16,CmpOp.ne.eval (wn k.val &&& 1) 0=isOdd k := by decide +kernel
  rw [idx,p] at c
  cases o:isOdd i <;> simp only [o,Bool.false_eq_true,if_false,if_true] at c
  · have result : Steps Images.verifyImage s 9 9 (evenCode.res.toState m) := tr.trans (path_steps evenCode trivial (init_entry m c))
    simp only [picked,order,o,Bool.false_eq_true,if_false]
    exact ⟨9,result,by decide,rfl⟩
  · have result : Steps Images.verifyImage s 5 5 (oddCode.res.toState m) := tr.trans (path_steps oddCode trivial (init_entry m c))
    simp only [picked,order,o,if_true]
    exact ⟨5,result,by decide,rfl⟩

theorem input (s : MachineState) (l : Fin 11) (i : Fin 16) (j : Fin 4) (a : Word) (x y : Node129) (h:Need s l i j a x y) :
    PairInput .row (picked i s) 5 l.val (i.val/2) j.val a (left i x y) (right i x y) := by
  have head : ((s.getReg .x19+s.getReg .x20)+(parentIndex (s.getReg .x28) <<< 16))=raw 5 l.val (i.val/2) j.val := by
    rw [h.tag,h.shift,h.index,parentIndexNat,VerifyForestEdge.shifted]
    unfold raw wn;rw [←BitVec.ofNat_add,←BitVec.ofNat_add];congr 1;omega
  cases o:isOdd i <;> simp only [picked,order,left,right,o,if_false,if_true,Bool.false_eq_true]
  · exact ⟨head,h.addr,h.xl,h.xh,h.xb,h.yl,h.yh,h.yb⟩
  · exact ⟨head,h.addr,h.yl,h.yh,h.yb,h.xl,h.xh,h.xb⟩

def route (j:Fin 4) : Word := if j.val=0 then 0x1754 else 0x1a28
def rawTop (l:Fin 11) (j:Fin 4) (v:Word) : Word :=
  (v &&& ((if BitVec.ult ((wn j.val ||| wn l.val) &&& 0xffffffff) 1 then 1 else 0) + 0xffffffffffffffff)) &&& 1
def projected (l:Fin 11) (j:Fin 4) (r:BitVec 256) : Node129 :=
  if l.val=0 ∧ j.val=0 then Frames.asWide (loNode r) else loNode129 r

theorem topCalc (l:Fin 11) (j:Fin 4) (r:BitVec 256) :
    rawTop l j (r.extractLsb' 128 64) = topBit64 (projected l j r).2.2 := by
  have narrow : ∀l:Fin 11,∀j:Fin 4,BitVec.ult ((wn j.val ||| wn l.val) &&& 0xffffffff) 1=decide (l.val=0 ∧ j.val=0) := by decide +kernel
  unfold rawTop projected;rw [narrow]
  by_cases z:l.val=0 ∧ j.val=0
  · simp [z,Frames.asWide,topBit64]
  · simp only [z,decide_false,Bool.false_eq_true,if_false]
    change (r.extractLsb' 128 64 &&& (-1:Word)) &&& 1=topBit64 (r.extractLsb' 128 1)
    rw [show (-1:Word)=BitVec.allOnes 64 by decide,BitVec.and_allOnes]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and,BitVec.extractLsb'_toNat,topBit64,BitVec.toNat_ofNat]
    simp [Nat.and_one_is_mod,Nat.mod_mod_of_dvd];omega

end ShrincsGolfCandidate.Sparse2928.VerifyForestMerge

import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestTier
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestTiers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestRows VerifyForestRuntime
open VerifyForestEdge (wn)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

def runPc (rem : Nat) : Word := if rem=0 then 0x1758 else 0x1a2c
def halve (i : Fin 16) : Fin 16 := ⟨i.val/2,by have:=i.isLt;omega⟩

structure Cursor (s:MachineState) (rem:Nat) (i:Fin 16) (x:Node129) : Prop where
  pc : s.pc=runPc rem
  level : s.getReg .x24=wn rem
  index : s.getReg .x28=wn i.val
  lo : s.getReg .x30=x.1
  hi : s.getReg .x29=x.2.1
  bit : s.getReg .x31=topBit64 x.2.2

noncomputable def total (co:DigestGate.Coordinates) (l:Fin 11) : Nat → Nat
  | 0=>0
  | f+1=>if h:f<4 then VerifyForestTier.calls co l ⟨f,h⟩ + total co l f else 0

noncomputable def treeOn (ans:Tape) (co:DigestGate.Coordinates) (p:Wire.Decoded) (l:Fin 11) :
    Nat → Nat → Fin 16 → Node129 → Node129
  | 0,_,_,cur=>cur
  | f+1,n,i,cur=>if h:f<4 then
      let j:Fin 4:=⟨f,h⟩
      treeOn ans co p l f (n+VerifyForestTier.calls co l j) (halve i) (VerifyForestTier.value ans n co p l j i cur)
    else cur

theorem run (ans:Tape) (l:Fin 11) (co:DigestGate.Coordinates) (p:Wire.Decoded) (rem n:Nat)
    (s:MachineState) (i:Fin 16) (cur:Node129) (h:Cursor s rem i cur) (regs:Registers s l (address co l))
    (c:Cache s l co p) (small:rem≤depth l.val) :
    let cnt:=total co l rem
    let result:=treeOn ans co p l rem n i cur
    ∃ t k cost,Trace Images.verifyImage ans n s k cost cnt cnt t ∧ k≤85*rem+17*cnt ∧ cost≤214*rem+146*cnt ∧
      t.pc=0x1758 ∧ t.getReg .x30=result.1 ∧ t.getReg .x29=result.2.1 ∧ t.getReg .x31=topBit64 result.2.2 ∧
      Registers t l (address co l) ∧ Cache t l co p ∧ (∀ a:Word,safe a→t.getMem a=s.getMem a) := by
  induction rem generalizing n s i cur with
  | zero =>
    exact ⟨s,0,0,Trace.empty _ _,Nat.zero_le _,Nat.zero_le _,h.pc,h.lo,h.hi,h.bit,regs,c,fun a _=>rfl⟩
  | succ f ih =>
    have max : depth l.val≤4 :=by unfold depth;split <;> decide
    have f4:f<4:=by omega
    let j:Fin 4:=⟨f,f4⟩
    let rate:=VerifyForestTier.calls co l j
    let val:=VerifyForestTier.value ans n co p l j i cur
    have start:VerifyForestTier.Enter s (j.val+1) i.val cur :=⟨h.pc.trans (by simp [runPc]),h.level,h.index,h.lo,h.hi,h.bit⟩
    obtain ⟨t,k,cycles,tr,kb,cb,pc,lv,ix,lo,hi,bit,rs,cache,fr⟩:=
      VerifyForestTier.run ans n s l j i co p cur (by change f<depth l.val;omega) start regs c
    have ready:Cursor t f (halve i) val :=⟨pc,lv,ix,lo,hi,bit⟩
    obtain ⟨v,k',cycles',tr',kb',cb',ep,vl,vh,vb,reg',cache',frame⟩:=
      ih (n+rate) t (halve i) val ready rs cache (by omega)
    intro cnt res
    have join:=tr.trans tr'
    have counterEq:cnt=rate+total co l f :=by simp only [cnt,total,dif_pos f4];rfl
    have out:res=treeOn ans co p l f (n+rate) (halve i) val :=by simp only [res,treeOn,dif_pos f4];rfl
    rw [out,counterEq]
    refine ⟨v,k'+k,cycles+cycles',join,?_,?_,ep,vl,vh,vb,reg',cache',fun a ha=>(frame a ha).trans (fr a ha)⟩
    · change k≤85+17*(count l j.val+rawDigit co l (VerifyForestTier.digitOrd j)) at kb
      have eq:rate=count l j.val+rawDigit co l (VerifyForestTier.digitOrd j)+1:=rfl
      omega
    · change cycles≤214+146*(count l j.val+rawDigit co l (VerifyForestTier.digitOrd j)) at cb
      have eq:rate=count l j.val+rawDigit co l (VerifyForestTier.digitOrd j)+1:=rfl
      omega

end ShrincsGolfCandidate.Sparse2928.VerifyForestTiers
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestTiers.run

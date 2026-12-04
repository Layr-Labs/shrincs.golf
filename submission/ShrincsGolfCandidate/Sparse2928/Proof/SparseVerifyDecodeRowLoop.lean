import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodePutBlocks
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeRowLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeDivWord VerifyDecodePut
set_option maxRecDepth 11000
set_option maxHeartbeats 800000

def write (m : Word→Word) (j k d : Nat) : Word→Word :=
  let a:=slot j k
  fun p => if p==alignToDword a then replaceWord32 (m (alignToDword a)) (byteOffset a/4) ((W d).truncate 32) else m p
def writeAll (j k : Nat) (m : Word→Word) : List Nat→Word→Word
  | [] => m
  | d::ds => writeAll j (k+1) (write m j k d) ds

abbrev keep (r : Reg) : Prop := r∉[Reg.x8,.x9,.x20,.x21,.x22,.x23,.x24,.x30]
structure State (s : MachineState) (j : Fin 11) (k sum rank : Nat) : Prop where
  x8 : s.getReg .x8=W k
  x9 : s.getReg .x9=W rank
  x10 : s.getReg .x10=W j.val
  x18 : s.getReg .x18=W (outBase j)
  x19 : s.getReg .x19=W (count j)
  x20 : s.getReg .x20=W (VerifyDecodeData.row (VerifyDecodeDigit.isLast j) k)
  x28 : s.getReg .x28=3
  x30 : s.getReg .x30=W sum

private theorem below : ∀ j : Fin 11, ∀ k : Fin 5, (alignToDword (slot j k)).toNat<0xfffe00 := by decide +kernel
theorem table_write {s t : MachineState} {j : Fin 11} {k : Fin 5} {d : Nat}
    (hm:t.mem=write s.mem j k d) (tab : VerifyDecodeData.Present s) : VerifyDecodeData.Present t := by
  intro a ha
  have ne : a ≠ alignToDword (slot j k) := by intro h;rw [h] at ha;exact Nat.not_le_of_lt (below j k) ha
  change t.mem a=_
  simp only [hm,write,if_neg (by simpa using ne : ¬(a==alignToDword (slot j k))=true)]
  exact tab a ha

theorem body (s : MachineState) (j : Fin 11) (k : Fin 5) (sum : Fin 17) (rank : Nat)
    (pc : s.pc=0x13a8) (st : State s j k sum rank) (table : VerifyDecodeData.Present s) (rbound:rank<2^31) :
    let v:=VerifyDecodeDigit.result j k sum rank
    ∃ n t, Steps Images.verifyImage s n n t ∧ n≤116 ∧
      t.pc=(if k.val+1=count j then 0x12b4 else 0x13a8) ∧
      State t j (k.val+1) (sum.val-v.1) v.2 ∧ t.mem=write s.mem j k v.1 ∧
      (∀ r, keep r → t.getReg r=s.getReg r) := by
  intro v
  obtain ⟨d,u,path,cost,upc,ur,ud,fr⟩ := VerifyDecodeDigit.digit s j k sum rank pc
    ⟨st.x8,st.x10,st.x28,st.x30⟩ st.x9 rbound st.x20 table
  have eq8 := (fr.1 .x8 (by decide)).trans st.x8
  have eq18 := (fr.1 .x18 (by decide)).trans st.x18
  have ht := (fr.1 .x20 (by decide)).trans st.x20
  have h19 := (fr.1 .x19 (by decide)).trans st.x19
  have htN : VerifyDecodeData.row (VerifyDecodeDigit.isLast j) k.val + 34 =
      VerifyDecodeData.row (VerifyDecodeDigit.isLast j) (k.val+1) := by unfold VerifyDecodeData.row;omega
  have step:=execute u j k upc eq18 eq8
  have right : ∀ r,keep r → (afterPut u).getReg r=s.getReg r := by
    intro r hr
    unfold keep at hr
    apply (frame u r ?_).trans (fr.1 r ?_) <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at * <;> tauto
  have sb:= (VerifyDecodeDigit.bounds j k sum rank).1
  refine ⟨d+8,_,path.trans step,by omega,stop u j k eq8 h19,?_,?_,right⟩
  · exact ⟨nextSlot u k eq8,(frame u .x9 (by decide)).trans ur,
      (right .x10 (by decide)).trans st.x10,(right .x18 (by decide)).trans st.x18,
      (right .x19 (by decide)).trans st.x19,(nextTable u _ ht).trans (congrArg W htN),
      (right .x28 (by decide)).trans st.x28,nextSum u sum v.1 ((fr.1 .x30 (by decide)).trans st.x30) ud (by have h:=sum.isLt;omega) sb⟩
  · rw [memory u j k eq18 eq8,ud]
    change write u.mem j k v.1=write s.mem j k v.1
    rw [fr.2]

theorem rows (fuel : Nat) (s : MachineState) (j : Fin 11) (k sum rank : Nat)
    (pos : k+fuel=count j) (live : 0<fuel) (sumBound:sum<17) (rankBound:rank<2^31)
    (pc : s.pc=0x13a8) (st:State s j k sum rank) (table:VerifyDecodeData.Present s) :
    ∃ n t, Steps Images.verifyImage s n n t ∧ n≤116*fuel ∧ t.pc=0x12b4 ∧
      t.mem=writeAll j k s.mem (RankedWords.unrank (VerifyDecodeDigit.isLast j) k sum rank fuel) ∧
      (∀ r, keep r → t.getReg r=s.getReg r) ∧ VerifyDecodeData.Present t := by
  induction fuel generalizing s k sum rank with
  | zero => omega
  | succ f ih =>
    have countBound : count j≤5 := by unfold count;split <;> decide
    let kk : Fin 5:=⟨k,by omega⟩
    let ss : Fin 17:=⟨sum,sumBound⟩
    let v:=VerifyDecodeDigit.result j kk sum rank
    obtain ⟨n,t,path,cost,stop,next,mem,regs⟩:=body s j kk ss rank pc st table rankBound
    change t.mem=write s.mem j k v.1 at mem
    have out:=table_write (j:=j) (k:=kk) mem table
    have small : v.2≤rank := (VerifyDecodeDigit.bounds j kk sum rank).2
    change t.pc=(if k+1=count j then _ else _) at stop
    change ∃ (n : Nat) (t : MachineState), _ ∧ _ ∧ _ ∧ t.mem=writeAll j (k+1) (write s.mem j k v.1)
      (RankedWords.unrank (VerifyDecodeDigit.isLast j) (k+1) (sum-v.1) v.2 f) ∧ _
    cases f with
    | zero =>
      rw [if_pos (by omega)] at stop
      exact ⟨n,t,path,by omega,stop,mem,regs,out⟩
    | succ g =>
      rw [if_neg (by omega)] at stop
      obtain ⟨n',u,path',cost',stop',mem',regs',out'⟩:=ih t (k+1) (sum-v.1) v.2
        (by omega) (by omega) (by omega) (by omega) stop next out
      rw [mem] at mem'
      exact ⟨n+n',u,path.trans path',by omega,stop',mem',
        fun r h => (regs' r h).trans (regs r h),out'⟩

end ShrincsGolfCandidate.Sparse2928.VerifyDecodeRowLoop
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeRowLoop.rows

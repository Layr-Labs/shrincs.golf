import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodePickEntry
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeDivWord
set_option maxRecDepth 10000
set_option maxHeartbeats 850000

def isLast (j : Fin 11) : Bool := decide (j.val=10)
def result (j : Fin 11) (k : Fin 5) (sum rank : Nat) :=
  let last:=isLast j
  RankedWords.pick (RankedWords.suffixWays last (k.val+1)) (RankedWords.slotCap last k.val) sum rank

theorem range (ways : Nat→Nat) (sum fuel digit rank : Nat) :
    let v:=RankedWords.scan ways sum fuel digit rank
    digit≤v.1 ∧ v.1≤digit+fuel ∧ v.2≤rank := by
  induction fuel generalizing digit rank with
  | zero => simp [RankedWords.scan]
  | succ n ih =>
    rw [RankedWords.scan]
    split
    · simp
    · obtain ⟨a,b,c⟩:=ih (digit+1) (rank-ways (sum-digit))
      exact ⟨by omega,by omega,by omega⟩

theorem bounds (j : Fin 11) (k : Fin 5) (sum rank : Nat) :
    (result j k sum rank).1≤sum ∧ (result j k sum rank).2≤rank := by
  unfold result RankedWords.pick
  obtain ⟨_,b,c⟩:=range (RankedWords.suffixWays (isLast j) (k.val+1)) sum (min (RankedWords.slotCap (isLast j) k.val) sum) 0 rank
  dsimp only at *
  exact ⟨(by simpa using b : _ ≤ min _ sum) |>.trans (Nat.min_le_right _ _),c⟩

private theorem weakened {s t : MachineState} (f : VerifyDecodePickEntry.Frame s t) : VerifyDecodePick.Frame s t := by
  refine ⟨?_,f.2⟩
  intro g hg
  apply f.1
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at *
  tauto

theorem digit (s : MachineState) (j : Fin 11) (k : Fin 5) (sum : Fin 17) (rank : Nat)
    (pc:s.pc=0x13a8) (fixed : VerifyDecodePickEntry.Fixed s j k sum)
    (r : s.getReg .x9=W rank) (rk : rank<2^31)
    (start : s.getReg .x20=W (VerifyDecodeData.row (isLast j) k.val))
    (table : VerifyDecodeData.Present s) :
    let v:=result j k sum rank
    ∃ n t, Steps Images.verifyImage s n n t ∧ n≤108 ∧ t.pc=0x1388 ∧
      t.getReg .x9=W v.2 ∧ t.getReg .x21=W v.1 ∧ VerifyDecodePick.Frame s t := by
  intro v
  let base:=VerifyDecodeData.row (isLast j) k.val
  let ways:=RankedWords.suffixWays (isLast j) (k.val+1)
  let cap:=RankedWords.slotCap (isLast j) k.val
  have cpos : 0<cap ∧ cap≤11 := by
    dsimp [cap,RankedWords.slotCap];split_ifs <;> decide
  obtain ⟨d,t,entry,cost,atPC,f,zero,live⟩:=VerifyDecodePickEntry.prepare s j k sum pc fixed
  have rankW : t.getReg .x9=W rank := (f.1 .x9 (by decide)).trans r
  by_cases empty : sum.val=0
  · have endPc : t.pc=0x1388 := atPC.trans (if_pos empty)
    have res : v=(0,rank) := by simp [v,result,RankedWords.pick,empty,RankedWords.scan]
    rw [res]
    exact ⟨d,t,entry,by omega,endPc,rankW,zero,weakened f⟩
  · have sumPos : 0<sum.val := by omega
    have bound : sum.val≤16 := by have h:=sum.isLt;omega
    have atPick : t.pc=0x13d8 := atPC.trans (if_neg empty)
    let h:=min cap sum.val
    have hp : 0<h := Nat.lt_min.mpr ⟨cpos.1,sumPos⟩
    obtain ⟨f0,he⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    obtain ⟨fuel,point⟩:=live sumPos
    change t.getReg .x22=W h at fuel
    rw [he] at fuel
    have cursor : VerifyDecodePick.Cursor t base sum (f0+1) 0 rank := by
      refine ⟨rankW,zero,fuel,?_⟩
      rw [point,start]
      simpa [VerifyDecodePick.ptr,base] using BitVec.ofNat_add_ofNat (n:=64) base (2*sum.val)
    have ht : VerifyDecodePick.Table t base sum ways := by
      refine ⟨?_,?_,?_⟩
      · intro i h
        exact (VerifyDecodeData.bounds (isLast j) k ⟨sum.val-i,by omega⟩).1
      · intro i h
        let ix : Fin 17:=⟨sum.val-i,by omega⟩
        have eq := congrArg (fun mm : Word→Word => (extractHalfword (mm (alignToDword (VerifyDecodeData.cell (isLast j) k.val ix.val)))
          (byteOffset (VerifyDecodeData.cell (isLast j) k.val ix.val)/2)).setWidth 64) f.2
        exact eq.trans (VerifyDecodeData.half s table (isLast j) k ix)
      · intro i h; exact (VerifyDecodeData.bounds (isLast j) k ⟨sum.val-i,by omega⟩).2.2
    have heq : f0+1=min cap sum.val := he.symm
    obtain ⟨n,t',path,hc,done,x9,x21,fr⟩:=VerifyDecodePick.scan ways base sum f0 0 rank t atPick cursor ht
      (by omega) bound rk
    have proj : RankedWords.scan ways sum (f0+1) 0 rank=v := by rw [heq];rfl
    rw [proj] at x9 x21
    exact ⟨d+n,t',entry.trans path,by omega,done,x9,x21,(weakened f).trans fr⟩

end ShrincsGolfCandidate.Sparse2928.VerifyDecodeDigit
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeDigit.digit

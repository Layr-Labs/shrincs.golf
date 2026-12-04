import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeReadbackWord
import ShrincsGolfCandidate.Sparse2928.Proof.SparseExpected
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeReadback
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeDivWord VerifyDecodePut VerifyDecodeRowLoop VerifyDecodeRows
set_option maxRecDepth 9000
set_option maxHeartbeats 700000

theorem before (m : Word→Word) (i : Fin 80) (j : Fin 11) (k : Nat) (digits : List Nat)
    (len : k+digits.length≤5) (lt : i.val<25+5*j.val+k) :
    read32 (writeAll j k m digits) (lane i)=read32 m (lane i) := by
  induction digits generalizing k m with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.length_cons] at len
    change read32 (writeAll j (k+1) (write m j k x) xs) _=_
    rw [ih _ _ (by omega) (by omega)]
    have h:=one m i j ⟨k,by omega⟩ x
    exact h.trans (if_neg (show i.val ≠ 25+5*j.val+k from Nat.ne_of_lt lt))

theorem atDigit (m : Word→Word) (i : Fin 80) (j : Fin 11) (k : Nat) (digits : List Nat)
    (t : Nat) (len : k+digits.length≤5) (ht : t<digits.length) (addr : i.val=25+5*j.val+k+t) :
    read32 (writeAll j k m digits) (lane i)=(W (digits.getD t 0)).truncate 32 := by
  induction digits generalizing k m t with
  | nil=>simp at ht
  | cons x xs ih=>
    simp only [List.length_cons] at len ht
    change read32 (writeAll j (k+1) (write m j k x) xs) _=_
    cases t with
    | zero=>
      rw [before (write m j k x) i j (k+1) xs (by omega) (by omega)]
      have h:=one m i j ⟨k,by omega⟩ x
      exact h.trans (if_pos (by simpa using addr))
    | succ n=>exact ih (write m j k x) (k+1) n (by omega) (by omega) (by omega)

theorem unrank_len (b : Bool) (k sum r n : Nat) : (RankedWords.unrank b k sum r n).length=n := by
  induction n generalizing k sum r with
  | zero=>rfl
  | succ n ih=>simp only [RankedWords.unrank,List.length_cons,ih]

theorem word_len (work : Nat→Nat) (j : Nat) : (word work j).length=count j := unrank_len _ _ _ _ _

theorem rows_before (work : Nat→Nat) (m : Word→Word) (i : Fin 80) (j n : Nat) (len : j+n≤11)
    (lt : i.val<25+5*j) : read32 (writeRows work m j n) (lane i)=read32 m (lane i) := by
  induction n generalizing j m with
  | zero=>rfl
  | succ n ih=>
    change read32 (writeRows work (writeAll j 0 m (word work j)) (j+1) n) _=_
    rw [ih _ _ (by omega) (by omega)]
    exact before m i ⟨j,by omega⟩ 0 (word work j) (by rw [word_len];simp [count];split <;> decide) (by omega)

theorem rows_at (work : Nat→Nat) (m : Word→Word) (i : Fin 80) (j n : Nat) (r : Fin 11) (k : Nat)
    (len : j+n≤11) (lo : j≤r.val) (hi : r.val<j+n) (kc : k<count r.val)
    (addr : i.val=25+5*r.val+k) : read32 (writeRows work m j n) (lane i)=
      (W ((word work r.val).getD k 0)).truncate 32 := by
  induction n generalizing j m with
  | zero=>omega
  | succ n ih=>
    change read32 (writeRows work (writeAll j 0 m (word work j)) (j+1) n) _=_
    have small : count r.val ≤ 5 := by unfold count;split <;> decide
    by_cases first : j=r.val
    · subst j
      rw [rows_before work _ i (r.val+1) n (by omega) (by omega)]
      exact atDigit m i r 0 (word work r.val) k (by rw [word_len];omega) (by rwa [word_len]) (by omega)
    · exact ih _ _ (by omega) (by omega) (by omega)

def matrixIndex (j : Fin 11) (k : Fin 5) : Fin 80 := ⟨25+5*j.val+k.val,by have :=j.isLt;have:=k.isLt;omega⟩
theorem raw (m : Word→Word) (d : BitVec 256) (j : Fin 11) (k : Fin 5) (hk : k.val<count j.val) :
    read32 (writeRows (Expected.work d) m 0 11) (slot j k)=
      (W ((Expected.row d j.val).getD k.val 0)).truncate 32 := by
  have align : ∀j:Fin 11,∀k:Fin 5,lane (matrixIndex j k)=slot j k := by decide +kernel
  rw [←align j k];exact rows_at _ _ _ 0 11 j k.val (by decide) (by omega) j.isLt hk rfl

theorem header_word (m : Word→Word) (work : Nat→Nat) (i : Fin 25) :
    read32 (writeRows work m 0 11) (lane i)=read32 m (lane i) :=
  rows_before _ _ ⟨i.val,i.isLt.trans (by decide)⟩ 0 11 (by decide) i.isLt

end ShrincsGolfCandidate.Sparse2928.VerifyDecodeReadback
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeReadback.raw
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeReadback.header_word

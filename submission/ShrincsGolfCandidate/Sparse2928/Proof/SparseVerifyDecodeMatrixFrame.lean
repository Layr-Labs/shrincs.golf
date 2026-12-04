import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeFrame
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeMatrixFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodePut VerifyDecodeRowLoop VerifyDecodeRows
set_option maxHeartbeats 550000
def outside (a : Word) := a.toNat<0xffeb68 ∨ 0xffec48≤a.toNat
private theorem address_range : ∀ (j : Fin 11) (k : Fin 5),
    0xffeb68≤(alignToDword (slot j k)).toNat ∧ (alignToDword (slot j k)).toNat<0xffec48 := by decide +kernel

theorem one (m : Word→Word) (j : Fin 11) (k : Fin 5) (v : Nat) (a : Word) (ha:outside a) :
    write m j k v a=m a := by
  have bounds:=address_range j k
  have neq:a ≠ alignToDword (slot j k):=by intro h;unfold outside at ha;rw [h] at ha;omega
  simp [write,neq]

theorem list (m : Word→Word) (j : Fin 11) (k : Nat) (vs : List Nat) (bound:k+vs.length≤5) (a : Word) (ha:outside a) :
    writeAll j k m vs a=m a := by
  induction vs generalizing k m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at bound
    exact (ih (write m j k x) (k+1) (by omega)).trans (one m j ⟨k,by omega⟩ x a ha)

theorem len_unrank (l : Bool) (k amt rank n : Nat) : (RankedWords.unrank l k amt rank n).length=n := by
  induction n generalizing k amt rank with
  | zero => rfl
  | succ n ih => simp [RankedWords.unrank,ih]

theorem matrix (work : Nat→Nat) (m : Word→Word) (j n : Nat) (bound:j+n≤11) (a : Word) (ha:outside a) :
    writeRows work m j n a=m a := by
  induction n generalizing j m with
  | zero => rfl
  | succ n ih =>
    let jj : Fin 11:=⟨j,by omega⟩
    have len : (word work j).length=count j := len_unrank ..
    have cap : (word work j).length≤5 := by rw [len];unfold count;split <;> decide
    exact (ih (writeAll j 0 m (word work j)) (j+1) (by omega)).trans (list m jj 0 (word work j) (by omega) a ha)

theorem finish {s a t : MachineState} (f : VerifyDecodeFrame.Frame s a) (work : Nat→Nat)
    (mem:t.mem=writeRows work a.mem 0 11) (fr:VerifyDecodeRowHead.preserves a t) : VerifyDecodeFrame.Frame s t := by
  have h (x : Word) (hx:outside x) : t.getMem x=a.getMem x :=
    (congrFun mem x).trans (matrix work a.mem 0 11 (by decide) x hx)
  refine ⟨(fr .x2 (by decide)).trans f.sp,?_,?_,?_⟩
  · intro i
    exact (h _ (Or.inl ((by decide +kernel : ∀ ii : Fin 9,(VerifyDecodeFrame.address ii).toNat<0xffeb68) i))).trans (f.saves i)
  · intro r hr
    exact (fr r (by cases r <;> first | decide | exact False.elim (absurd hr (by decide)))).trans (f.regs r hr)
  · intro x hx
    exact (h _ (by rcases hx.2 with t|t;exact Or.inl (by omega);exact Or.inr t)).trans (f.mem x hx)
end ShrincsGolfCandidate.Sparse2928.VerifyDecodeMatrixFrame

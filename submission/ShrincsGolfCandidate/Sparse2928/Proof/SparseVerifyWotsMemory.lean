import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsMath
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeReadbackWord
namespace ShrincsGolfCandidate.Sparse2928.VerifyWotsMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open VerifyWotsDigitStep VerifyWotsBodies VerifyWotsLoops
open VerifyDecodeReadback (read32 word_halves)
set_option maxRecDepth 10000
set_option maxHeartbeats 700000

theorem limits : ∀ j : Fin 24, 0xffea88≤(alignToDword (slot j.val)).toNat ∧
    (alignToDword (slot j.val)).toNat<0xffeae8 ∧ byteOffset (slot j.val)/4<2 := by decide +kernel

theorem frame (m : Word→Word) (j : Nat) (ds : List Nat) (bound:j+ds.length≤24) (a : Word)
    (out:a.toNat<0xffea88 ∨ 0xffeae8≤a.toNat) : writeDigits m j ds a=m a := by
  induction ds generalizing j m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at bound
    have small : j<24 := by omega
    have notEq : a≠alignToDword (slot j) := by intro eq;rw [eq] at out;have hlo : 0xffea88≤(alignToDword (slot j)).toNat := (limits ⟨j,small⟩).1;have hhi : (alignToDword (slot j)).toNat<0xffeae8 := (limits ⟨j,small⟩).2.1;omega
    rw [writeDigits,ih _ _ (by omega)]
    simp [write,notEq]

private theorem loc : ∀ i j:Fin 24,
    (alignToDword (slot i)=alignToDword (slot j) ∧ byteOffset (slot i)/4=byteOffset (slot j)/4) ↔ i.val=j.val := by decide +kernel
theorem one (m : Word→Word) (i j : Fin 24) (d : Nat) :
    read32 (write m j d) (slot i) =
      if i.val=j.val then (W d).truncate 32 else read32 m (slot i) := by
  let a:=slot i;let b:=slot j
  let ia : Fin 2:=⟨byteOffset a/4,(limits i).2.2⟩;let ib : Fin 2:=⟨byteOffset b/4,(limits j).2.2⟩
  have both:=loc i j
  by_cases ha:alignToDword a=alignToDword b
  · have hc:(ia=ib)↔i.val=j.val := by simpa only [ia,ib,Fin.mk.injEq,a,b,ha,true_and] using both
    change extractWord32 (if alignToDword a==alignToDword b then _ else _) ia.val=_
    rw [if_pos (by simpa using ha : (alignToDword a==alignToDword b)=true)]
    rw [word_halves (m (alignToDword b)) _ ia ib]
    by_cases e:ia=ib
    · rw [if_pos e,if_pos (hc.mp e)]
    · rw [if_neg e,if_neg (fun h=>e (hc.mpr h))]
      change extractWord32 (m (alignToDword b)) _=extractWord32 (m (alignToDword a)) _;rw [ha]
  · have neq:i.val≠j.val := fun eq=>ha (both.mpr eq).1
    change extractWord32 (if alignToDword a==alignToDword b then _ else _) _=_
    rw [if_neg (by simpa using ha : ¬(alignToDword a==alignToDword b)=true),if_neg neq]
    rfl


theorem before (m : Word→Word) (j : Nat) (ds : List Nat) (i : Fin 24)
    (done:i.val<j) (bound:j+ds.length≤24) :
    read32 (writeDigits m j ds) (slot i)=read32 m (slot i) := by
  induction ds generalizing m j with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons] at bound
    let jj:Fin 24:=⟨j,by omega⟩
    rw [writeDigits, ih _ _ (by omega) (by omega)]
    exact (one m i jj v).trans (if_neg (by change i.val≠j;omega))

theorem read (m : Word→Word) (j : Nat) (ds : List Nat) (i : Fin ds.length)
    (bound:j+ds.length≤24) :
    read32 (writeDigits m j ds) (slot (j+i.val))=(W ds[i.val]).truncate 32 := by
  induction ds generalizing m j with
  | nil => exact Fin.elim0 i
  | cons v vs ih =>
    simp only [List.length_cons] at bound
    let jj:Fin 24:=⟨j,by omega⟩
    rcases i with ⟨_ | k,hk⟩
    · simp only [Nat.add_zero,List.getElem_cons_zero,writeDigits]
      rw [before _ (j+1) vs jj (show j<j+1 by omega) (by omega)]
      exact (one m jj jj v).trans (if_pos rfl)
    · change read32 (writeDigits (write m j v) (j+1) vs) (slot (j+(k+1))) = _
      rw [show j+(k+1)=(j+1)+k by omega]
      exact ih (write m j v) (j+1) ⟨k,by simpa using hk⟩ (by omega)

end ShrincsGolfCandidate.Sparse2928.VerifyWotsMemory
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWotsMemory.read

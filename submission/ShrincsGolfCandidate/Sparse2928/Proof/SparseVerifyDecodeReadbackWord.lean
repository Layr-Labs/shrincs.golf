import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeRows
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeReadback
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeDivWord VerifyDecodePut VerifyDecodeRowLoop
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def read32 (m : Word→Word) (a : Word) : BitVec 32 := extractWord32 (m (alignToDword a)) (byteOffset a/4)
def lane (i : Nat) := W (0xffeb08+4*i)

theorem word_halves (m : Word) (v : BitVec 32) (i k : Fin 2) :
    extractWord32 (replaceWord32 m k.val v) i.val=if i=k then v else extractWord32 m i.val := by
  fin_cases i <;> fin_cases k <;> simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,↓reduceIte,Fin.zero_ne_one,one_ne_zero] <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro b hb <;> interval_cases b <;>
    simp [extractWord32,replaceWord32,BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,
      BitVec.truncate,BitVec.zeroExtend]

private theorem slots : ∀i:Fin 80,∀j:Fin 11,∀k:Fin 5,
    (alignToDword (lane i)=alignToDword (slot j k) ∧ byteOffset (lane i)/4=byteOffset (slot j k)/4) ↔
      i.val=25+5*j.val+k.val := by decide +kernel
private theorem bounds1 : ∀ i:Fin 80,byteOffset (lane i)/4<2 := by decide +kernel
private theorem bounds2 : ∀ j:Fin 11,∀k:Fin 5,byteOffset (slot j k)/4<2 := by decide +kernel

theorem one (m : Word→Word) (i : Fin 80) (j : Fin 11) (k : Fin 5) (d : Nat) :
    read32 (write m j k d) (lane i) =
      if i.val=25+5*j.val+k.val then (W d).truncate 32 else read32 m (lane i) := by
  let a:=lane i;let b:=slot j k
  let ia : Fin 2:=⟨byteOffset a/4,bounds1 i⟩;let ib : Fin 2:=⟨byteOffset b/4,bounds2 j k⟩
  have both:=slots i j k
  by_cases ha:alignToDword a=alignToDword b
  · have hc:(ia=ib)↔i.val=25+5*j.val+k.val := by simpa only [ia,ib,Fin.mk.injEq,a,b,ha,true_and] using both
    change extractWord32 (if alignToDword a==alignToDword b then _ else _) ia.val=_
    rw [if_pos (by simpa using ha : (alignToDword a==alignToDword b)=true)]
    rw [word_halves (m (alignToDword b)) _ ia ib]
    by_cases e:ia=ib
    · rw [if_pos e,if_pos (hc.mp e)]
    · rw [if_neg e,if_neg (fun h=>e (hc.mpr h))]
      change extractWord32 (m (alignToDword b)) _=extractWord32 (m (alignToDword a)) _;rw [ha]
  · have neq:i.val≠25+5*j.val+k.val := fun eq=>ha (both.mpr eq).1
    change extractWord32 (if alignToDword a==alignToDword b then _ else _) _=_
    rw [if_neg (by simpa using ha : ¬(alignToDword a==alignToDword b)=true),if_neg neq]
    rfl

end ShrincsGolfCandidate.Sparse2928.VerifyDecodeReadback
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeReadback.one

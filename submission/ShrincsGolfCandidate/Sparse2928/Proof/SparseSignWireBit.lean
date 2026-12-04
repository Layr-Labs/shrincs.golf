import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireBytes
namespace ShrincsGolfCandidate.Sparse2928.SignWireBit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
abbrev W (n : Nat) : Word := BitVec.ofNat 64 n
abbrev origin : Nat := 0xfff270
def addr (k : Nat) : Word := W (origin + 8*(k/64))
def expr (k : Nat) (value : E) : E :=
  let mem := E.ld (.c (addr k))
  let lane := k/8%8
  .bin (.st .b lane) mem (.bin .or (.un (.ld .bu lane) mem)
    (.bin .sll (.bin .and value (.c 1)) (.c (W (k%8)))))
def put (old value : Word) (j b : Nat) : Word :=
  replaceByte old j (((extractByte old j).zeroExtend 64 ||| ((value &&& 1) <<< b)).truncate 8)
theorem eval (s : MachineState) (k : Nat) (v : E) :
    (expr k v).eval s=put (s.getMem (addr k)) (v.eval s) (k/8%8) (k%8) := by
  change put _ _ _ ((W (k%8)).toNat%64)=_
  have h:(W (k%8)).toNat=k%8:=Nat.mod_eq_of_lt (by omega)
  rw [h,Nat.mod_eq_of_lt (show k%8<64 by omega)];rfl

theorem atBit (old v : Word) (j b n : Nat) (hj:j<8) (hb:b<8) (hn:n<64) :
    (put old v j b).getLsbD n = (old.getLsbD n || (decide (n=8*j+b) && v.getLsbD 0)) := by
  unfold put
  rw [SignWireBytes.replace_bit _ _ _ _ hn]
  split
  next inside =>
    have h1:n-8*j<8 := by omega
    have e:j*8+(n-8*j)=n := by omega
    have mask (z : Nat) : (1#64).getLsbD z=decide (z=0) := by
      by_cases h:z<64
      · interval_cases z <;> rfl
      · exact (BitVec.getLsbD_of_ge _ _ (by omega)).trans (by simp [show z≠0 by omega])
    simp only [BitVec.truncate,BitVec.zeroExtend,BitVec.getLsbD_setWidth,BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,extractByte,BitVec.getLsbD_ushiftRight,h1,
      show n-8*j<64 by omega,decide_true,Bool.true_and,e,mask]
    by_cases atPos:n=8*j+b
    · have off:n-8*j=b:=by omega
      simp [atPos,off,hb,e]
    · by_cases lt:n-8*j<b
      · simp [atPos,lt,e,show ¬b≤n-8*j by omega,h1]
      · simp [atPos,lt,e,show n-8*j-b≠0 by omega,h1]
  next outside =>
    simp [show n≠8*j+b by omega]

def ram (m : Word→Word) (k : Nat) (v : Word) (a : Word) :=
  if a=addr k then put (m a) v (k/8%8) (k%8) else m a
theorem ram_bit (m : Word→Word) (k q : Nat) (v : Word) (hk:k<23424) (hq:q<23424) :
    (ram m k v (addr q)).getLsbD (q%64)=
      ((m (addr q)).getLsbD (q%64) || (decide (q=k) && v.getLsbD 0)) := by
  by_cases same:addr q=addr k
  · rw [ram,if_pos same,atBit _ _ _ _ _ (by omega) (by omega) (by omega)]
    have l:=congrArg BitVec.toNat same
    simp only [addr,W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show origin+8*(q/64)<2^64 by unfold origin;omega),
      Nat.mod_eq_of_lt (show origin+8*(k/64)<2^64 by unfold origin;omega)] at l
    have iff : q%64=8*(k/8%8)+k%8 ↔ q=k :=by omega
    by_cases e:q=k
    · rw [decide_eq_true (iff.mpr e),decide_eq_true e]
    · rw [decide_eq_false (fun h=>e (iff.mp h)),decide_eq_false e]
  · rw [ram,if_neg same]
    simp [show q≠k from fun h=>same (congrArg addr h)]
end ShrincsGolfCandidate.Sparse2928.SignWireBit
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireBit.ram_bit

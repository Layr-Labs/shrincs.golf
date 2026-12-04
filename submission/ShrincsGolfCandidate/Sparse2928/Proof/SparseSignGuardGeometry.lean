import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardIdeal
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestGeometry
namespace ShrincsGolfCandidate.Sparse2928.SignGuardGeometry
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignGuardClimb VerifyForestRows

set_option maxRecDepth 12000
set_option maxHeartbeats 500000
private theorem allWithin (r:Fin 11) (j:Fin 4):j.val≤depth r.val:=by revert r j;decide +kernel
private theorem sameCap (r:Fin 11) (l:Fin 4):count r l.val=(SignGuardRoute.cap r l).val:=by revert r l;decide +kernel
private theorem bounded (r:Fin 11) (l:Fin 4):count r l.val<12:=by revert r l;decide +kernel
noncomputable def digit (co:DigestGate.Coordinates) (r:Fin 11) (l:Fin 4):Fin 12 :=
  ⟨rawDigit co r l.castSucc,lt_of_le_of_lt (wordBound co r l.castSucc (allWithin r l)) (bounded r l)⟩
theorem digit_ok (co:DigestGate.Coordinates) (r:Fin 11):SignGuardInner.digitsCap r (digit co r):=by
  intro l _
  change rawDigit co r l.castSucc≤_
  rw [←sameCap];exact wordBound co r l.castSucc (allWithin r l)
def address (co:DigestGate.Coordinates) (who:Fin 256):Word:=W (co.1.val+2^48*who.val)
def chosen (co:DigestGate.Coordinates) (r:Fin 11):Word:=W (VerifyDecodeRouteLow.owner co r)
private theorem ownEq (who:Fin 256) (owner:Owner):W who.val=W owner.addr ↔ who.val=owner.addr:=by
  constructor
  · intro eq;have v:=congrArg BitVec.toNat eq
    have lt:=owner.addr_lt;have small:=who.isLt
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show who.val<2^64 by omega),Nat.mod_eq_of_lt (show owner.addr<2^64 by omega)] using v
  · exact congrArg W

theorem terminal (co:DigestGate.Coordinates) (who:Fin 256):
    SignGuardIdeal.Alignment terminalShape (SampleTape.terminalRow (SampleTape.expand co)) (Fin.last 10)
      (VerifyForestRowRun.index co (Fin.last 10)) (digit co (Fin.last 10)) (address co who)
      (W who.val) (chosen co (Fin.last 10)) who.val:=by
  refine ⟨rfl,rfl,rfl,rfl,rfl,ownEq _ _,?_,?_⟩
  · intro j l eq;change (if l.val=3 then 11 else 7)=(if j.val=3 then 11 else 7);rw [eq]
  · intro j l eq
    change (RankedWords.terminal co.2.2.2.2.2).val ⟨min l.val 3,_⟩=(RankedWords.terminal co.2.2.2.2.2).val j.castSucc
    apply congrArg _;apply Fin.ext
    change min l.val 3=j.val;rw [eq];have b:=j.isLt;change j.val<3 at b;omega

theorem middle (co:DigestGate.Coordinates) (r:Fin 10) (who:Fin 256):
    SignGuardIdeal.Alignment middleShape (SampleTape.middleRow (SampleTape.expand co) r) r.castSucc
      (VerifyForestRowRun.index co r.castSucc) (digit co r.castSucc) (address co who)
      (W who.val) (chosen co r.castSucc) who.val:=by
  have sm:r.castSucc.val<10:=r.isLt
  have ne:r.val≠10:=by omega
  refine ⟨by simp [middleShape,depth,ne],?_,rfl,rfl,rfl,ownEq _ _,?_,?_⟩
  · change VerifyDecodeRouteLow.edge co r.castSucc=(co.2.2.1 r).val
    simp [VerifyDecodeRouteLow.edge,sm]
  · intro j l eq;change (if r.val=10 then _ else 6)=6;rw [if_neg ne]
  · intro j l eq
    change rawDigit co r.castSucc l.castSucc=(RankedWords.middle (co.2.2.2.2.1 r)).val j.castSucc
    rw [rawDigit,dif_pos sm];exact congrArg (RankedWords.middle (co.2.2.2.2.1 r)).val (Fin.ext eq)
end ShrincsGolfCandidate.Sparse2928.SignGuardGeometry
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardGeometry.middle
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardGeometry.terminal

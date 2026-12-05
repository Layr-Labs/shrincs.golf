import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRowClose
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRate
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestRowRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestRows VerifyForestRuntime VerifyForestClose
open VerifyDecodeRouteLow (edge)
set_option maxRecDepth 16000
set_option maxHeartbeats 650000
def index (co:DigestGate.Coordinates) (l:Fin 11) : Fin 16 := ⟨edge co l,edge_lt co l⟩
noncomputable def rowOn (ans:Tape) (n:Nat) (co:DigestGate.Coordinates) (p:Wire.Decoded) (l:Fin 11) (child:Option Node129) :=
  VerifyForestTiers.treeOn ans co p l (depth l.val) (n+((terminalDigit co l).val+1)) (index co l) (leafOn ans n l co p child)

theorem run (ans:Tape) (n:Nat) (s:MachineState) (co:DigestGate.Coordinates) (p:Wire.Decoded) (l:Fin 11) (child:Option Node129)
    (start:RowStart s l child) (d:Source s co p) (aux:VerifyForestCarry.Aux s) :
    let y:=rowOn ans n co p l child
    ∃ t k c, Trace Images.verifyImage ans n s k c 41 41 t ∧ k≤1180 ∧ c≤6988 ∧ Stored t y ∧ VerifyForestCarry.Aux t ∧
      (∀a:Word,external a→t.getMem a=s.getMem a) ∧ (if l.val=0 then t.pc=0x1b80 ∧ t.getReg .x2=sp ∧ t.getReg .x19=result ∧ t.getReg .x18=reader
       else RowStart t (previous l) (some y)) := by
  intro y
  let di:=(terminalDigit co l).val
  let h0:=leafOn ans n l co p child
  let i:=index co l
  obtain ⟨u,k1,c1,tr1,kb1,cb1,pc,lo,hi,bit,_,carry,fr1⟩:=guardPath ans n s l co p child start d aux
  obtain ⟨reg,cache,lvl,pin⟩:=carry
  have h:VerifyForestTiers.Cursor u (depth l.val) i h0 := ⟨pc.trans (by unfold VerifyForestTiers.runPc depth;split <;> rfl),
      lvl,pin,lo,hi,bit⟩
  obtain ⟨v,k2,c2,tr2,kb2,cb2,p2,l2,h2,b2,r2,cache2,fr2⟩:=
    VerifyForestTiers.run ans l co p (depth l.val) (n+(di+1)) u i h0 h reg cache (by omega)
  obtain ⟨close,store,auxEnd,fr3,status⟩:=finish v l co p y p2 r2 cache2 l2 h2 b2
  have amount:=row_cost co l
  have dep:depth l.val≤4:=by unfold depth;split <;> decide
  let hsh:=VerifyForestTiers.total co l (depth l.val)
  have eq:di+1+hsh=41:=amount
  have tr:=(tr1.trans tr2).trans (Trace.ofSteps close)
  refine ⟨_,9+(k2+k1),(c1+c2)+9,?_,?_,?_,store,auxEnd,?_,status⟩
  · change Trace _ _ _ _ _ _ (di+1+hsh+0) (di+1+hsh+0) _ at tr
    rw [eq] at tr;exact tr
  · change k1≤151+17*di at kb1
    change k2≤85*depth l.val+17*hsh at kb2
    omega
  · change c1≤283+146*di at cb1
    change c2≤214*depth l.val+146*hsh at cb2
    omega
  · intro a ext
    have safe_:safe a := by
      unfold external at ext
      change a.toNat<0xffe7a0 ∨ 0xffe888≤a.toNat ∧ _ at ext
      change (a.toNat<0xffe828 ∨ 0xffe848≤a.toNat) ∧ (a.toNat<0xffe848 ∨ 0xffe888≤a.toNat);omega
    exact (fr3 a ext).trans ((fr2 a safe_).trans (fr1 a ext))

end ShrincsGolfCandidate.Sparse2928.VerifyForestRowRun
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestRowRun.run

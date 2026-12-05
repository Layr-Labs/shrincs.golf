import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyKeyCompare
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperLoopState
namespace ShrincsGolfCandidate.Sparse2928.VerifyKeyCompare
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyKeyLanes VerifyKeyBytes
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def pkword (pk:PublicKey) (j:Fin 2):Word:=pk.extractLsb' (j.val*64) 64
def nodeword (n:Node129):Fin 2→Word:=![n.1,n.2.1]

private theorem halves (pk:PublicKey) (n:Node129): (∀ j:Fin 2,pkword pk j=nodeword n j) ↔
      Spec.packNode16 (node129To128 n)=pk := by
  constructor
  · intro h
    have a:=h 0;have b:=h 1
    change pk.extractLsb' 0 64=n.1 at a;change pk.extractLsb' 64 64=n.2.1 at b
    change n.2.1 ++ n.1=pk;rw [←a,←b];exact BitVec.extractLsb'_append_extractLsb'
  · intro eq;subst pk
    intro i;fin_cases i
    · exact BitVec.extractLsb'_append_eq_right
    · exact BitVec.extractLsb'_append_eq_left

private theorem equal_iff (pk:PublicKey) (n:Node129):TailEq (pkword pk) (nodeword n) 0 ↔
    Spec.packNode16 (node129To128 n)=pk := by
  rw [← halves]
  constructor
  · intro h j
    apply (all_eq _ _).1
    intro k
    let i:Fin 16:=⟨8*j.val+k.val,by omega⟩
    have w:=h i (Nat.zero_le _)
    change byteWord (pkword pk (half i)) (lane i)=byteWord (nodeword n (half i)) (lane i) at w
    have a:half i=j:=Fin.ext (by change (8*j.val+k.val)/8=j.val;omega)
    have b:lane i=k:=Fin.ext (by change (8*j.val+k.val)%8=k.val;omega)
    simpa only [a,b] using w
  · intro h i _;unfold equal;rw [h]

theorem finish (s:MachineState) (p:Wire.Decoded) (pk:PublicKey) (n:Node129) (pc:s.pc=0x21c8)
    (f:VerifyUpperLoop.Public s p pk) (lo:s.getMem 0xffeae8=n.1) (hi:s.getMem 0xffeaf0=n.2.1):
    ∃ k c t,Steps Images.verifyImage s k c t ∧ k≤112 ∧ c≤112 ∧
        fetch Images.verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧
        t.getReg .x10=if Spec.packNode16 (node129To128 n)=pk then 0 else 1 := by
  have start:Scan s 0 (pkword pk) (nodeword n):=
    ⟨⟨f.returnState.sp,f.pkReg,f.pkWords 0,f.pkWords 1,lo,hi,f.returnState⟩,pc,fun h _=>by omega,
       fun h=>by omega,fun h=>by omega⟩
  obtain ⟨k,t,pre,cost,p0,r,ret⟩:=scan s 0 _ _ start
  have reg:t.getReg .x10=if decide (Spec.packNode16 (node129To128 n)=pk) then 1 else 0:=by
    simpa only [equal_iff,decide_eq_true_eq] using r
  obtain ⟨j,c,u,tail,bk,bc,hf,hs,rr⟩:=VerifyTail.run t p0 ret _ reg
  exact ⟨_,_,_,pre.trans tail,by change k≤80 at cost;omega,by change k≤80 at cost;omega,hf,hs,
    by simpa only [decide_eq_true_eq] using rr⟩

end ShrincsGolfCandidate.Sparse2928.VerifyKeyCompare
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyKeyCompare.finish

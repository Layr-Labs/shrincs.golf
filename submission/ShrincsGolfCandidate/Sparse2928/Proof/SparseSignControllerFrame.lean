import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerState
namespace ShrincsGolfCandidate.Sparse2928.SignController
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
def scalar (n:Fin 5):Word:=W (0xfff258+4*n.val)

theorem otherCounter {s t:MachineState} (l:Fin 4) (fr:SignWotsCall.Frame s t l) (j:Fin 5) (neq:j.val≠l.val+1):
    t.getWord32 (scalar j)=s.getWord32 (scalar j):=by
  have sep(l:Fin 4)(j:Fin 5)(ne:j.val≠l.val+1):
      scalar j=SignWotsCall.neighbor l ∨ alignToDword (scalar j)≠alignToDword (SignWotsCall.addr l):=by revert l j;decide +kernel
  rcases sep l j neq with eq|diff
  · rw [eq];exact fr.half
  · apply congrArg (fun x=>extractWord32 x (byteOffset (scalar j)/4))
    apply fr.mem _ _ diff
    clear * - j;revert j;decide +kernel

theorem fixed_search {s t:MachineState} {sk r f} (l:Fin 4) (fr:SignWotsCall.Frame s t l) (st:Static s sk r f):Static t sk r f:=by
  have pair:=SignWotsCall.limits l
  have env(a:Word) (ok:SignWotsCall.safe a) (lo:a.toNat<0xfff258 ∨ 0xfff270≤a.toNat):t.getMem a=s.getMem a:=
    fr.mem a ok (by intro eq;rw [eq] at lo;omega)
  constructor
  all_goals first
    | exact (env _ (by decide) (by decide)).trans st.keyPtr
    | exact (env _ (by decide) (by decide)).trans st.ctrPtr
    | exact (env _ (by decide) (by decide)).trans st.nodePtr
    | exact (env _ (by decide) (by decide)).trans st.secretLo
    | exact (env _ (by decide) (by decide)).trans st.secretHi
    | exact (otherCounter l fr 0 (by omega)).trans st.digest
    | exact (env _ (by decide) (by decide)).trans st.ra
    | exact (env _ (by decide) (by decide)).trans st.out
    | exact (env _ (by decide) (by decide)).trans st.finalRa
    | exact SignWotsCall.table fr st.data
    | (intro i;apply (env _ ?_ ?_).trans (st.nonce i) <;> clear * - i <;> revert i <;> decide +kernel)
theorem fixed_tree {s t:MachineState} {sk r f} (l:Fin 4) (fr:∀ a,SignHtResult.keep l a→t.getMem a=s.getMem a) (st:Static s sk r f):Static t sk r f:=by
  have env(a:Word)(room:a.toNat<0xff7960 ∨ (0xffdee0≤a.toNat ∧ a.toNat<0xffe0d8) ∨ (0xffe0f0≤a.toNat ∧ a.toNat<0xffe178) ∨ 0xfff258≤a.toNat):=fr a (SignHtResult.unchanged l a room)
  constructor
  all_goals first
    | exact (env _ (by decide)).trans st.keyPtr
    | exact (env _ (by decide)).trans st.ctrPtr
    | exact (env _ (by decide)).trans st.nodePtr
    | exact (env _ (by decide)).trans st.secretLo
    | exact (env _ (by decide)).trans st.secretHi
    | exact (congrArg (fun x=>extractWord32 x 0) (env _ (by decide))).trans st.digest
    | exact (env _ (by decide)).trans st.ra
    | exact (env _ (by decide)).trans st.out
    | exact (env _ (by decide)).trans st.finalRa
    | (intro i;apply (env _ ?_).trans (st.nonce i);clear * - i;revert i;decide +kernel)
    | (intro a ha;exact (env a (by omega)).trans (st.data a ha))

theorem indexOther {s t:MachineState} (l j:Fin 4) (fr:SignWotsCall.Frame s t l) (ne:j≠l):
    t.getWord32 (SignWotsCall.addr j)=s.getWord32 (SignWotsCall.addr j):=by
  let k:Fin 5:=⟨j.val+1,by omega⟩
  have eq:scalar k=SignWotsCall.addr j:=by change W (0xfff258+4*(j.val+1))=W (0xfff25c+4*j.val);congr 1;omega
  rw [←eq];apply otherCounter l fr;intro f;apply ne;apply Fin.ext;change j.val+1=l.val+1 at f;omega

theorem treeCounter {s t:MachineState} (l j:Fin 4) (fr:∀ a,SignHtResult.keep l a→t.getMem a=s.getMem a):
    t.getWord32 (SignWotsCall.addr j)=s.getWord32 (SignWotsCall.addr j):=by
  apply congrArg (fun x=>extractWord32 x (byteOffset (SignWotsCall.addr j)/4))
  apply fr;apply SignHtResult.unchanged;exact Or.inr (Or.inr (Or.inr (SignWotsCall.limits j).1))

theorem array_search {s t:MachineState} (l:Fin 4) (fr:SignWotsCall.Frame s t l) (i:Fin 180) (k:Fin 3):
    t.getMem (SignHtWalk.lane i k)=s.getMem (SignHtWalk.lane i k):=by
  have bound:=SignWotsCall.limits l;have ik:=i.isLt;have kk:=k.isLt
  apply fr.mem
  · unfold SignWotsCall.safe;rw [SignHtReduce.sigNat];constructor <;> omega
  · intro eq;have q:=congrArg BitVec.toNat eq;rw [SignHtReduce.sigNat] at q;omega
end ShrincsGolfCandidate.Sparse2928.SignController
#print axioms ShrincsGolfCandidate.Sparse2928.SignController.fixed_tree

import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerNext
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerAppend
namespace ShrincsGolfCandidate.Sparse2928.SignController
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

theorem fixed_mem {s t:MachineState} {sk r f} (m:t.mem=s.mem)(old:Static s sk r f):Static t sk r f:=by
  cases s;cases t;cases m
  exact ⟨old.keyPtr,old.ctrPtr,old.nodePtr,old.secretLo,old.secretHi,old.nonce,old.digest,old.ra,old.out,old.finalRa,old.data⟩

theorem partial_mem {s t:MachineState} {sk r f acc n} (m:t.mem=s.mem)(old:Partial s sk r f acc n):Partial t sk r f acc n:=by
  have fixed:=fixed_mem m old.fixed
  cases s;cases t;cases m
  exact ⟨fixed,⟨old.root.lo,old.root.hi,old.root.top⟩,old.size,old.nodes,old.ctrs⟩

theorem body_regs {s t:MachineState} {l:Fin 4} (fr:SignWotsExit.Saved s t)(v:BodyRegs s l):BodyRegs t l:=
  ⟨(fr _ (by decide)).trans v.layer,(fr _ (by decide)).trans v.cursor,(fr _ (by decide)).trans v.len,(fr _ (by decide)).trans v.height,
   (fr _ (by decide)).trans v.layerTable,(fr _ (by decide)).trans v.widthTable⟩
theorem treeBody {s t:MachineState} {l:Fin 4}{y:Node129×List Node129} (out:SignHtNative.Output s t l y)(b:BodyRegs s l):BodyRegs t l:=
  ⟨(out.held 6).trans b.layer,(out.held 9).trans b.cursor,(out.held 1).trans b.len,(out.held 7).trans b.height,
    (out.held 8).trans b.layerTable,(out.held 11).trans b.widthTable⟩

theorem get_ctr_mem {s t:MachineState} (m:t.mem=s.mem) (a:Word):t.getWord32 a=s.getWord32 a:=by cases s;cases t;cases m;rfl

theorem completed {h:Hash} {sk:SecretKey} {r:BitVec 128}{f:Nat}{p:Position}{acc:Acc}{l:Fin 4}{n:Nat}{ds:Fin (htL l)→Nat}
    {before found entered ended:MachineState} (pre:Partial before sk r f acc (SignTreeEntry.cursor l))
    (scan:SignWotsCall.Frame before found l) (foundCtr:SignWotsCall.ctr found l n)
    (argMem:entered.mem=found.mem)
    (out:SignHtNative.Output entered ended l (run h (htTree sk l (inner p l) (address p l) ds))):
    let y:=run h (htTree sk l (inner p l) (address p l) ds)
    Partial ended sk r f (joined acc l n y) (SignTreeEntry.cursor l+htL l+htH l):=by
  intro y
  have sealed:=fixed_mem argMem (fixed_search l scan pre.fixed)
  have oldReg (i:Fin 180)(hi:i.val<SignTreeEntry.cursor l):SignHtWalk.Stored entered i (outputNode acc.nodes i):=by
    intro k;change entered.mem _=_
    rw [argMem];exact (array_search l scan i k).trans (pre.nodes i hi k)
  refine ⟨fixed_tree l out.frame sealed,⟨out.rootLo,out.rootHi,?_⟩,?_,fun i hi=>store h sk l p ds acc n entered ended out pre.size oldReg i hi,?_⟩
  · exact out.rootTop.trans (by apply BitVec.eq_of_toNat_eq;simp [topBit64,joined,y])
  · change (acc.nodes++y.2).length=_;rw [List.length_append,pre.size,out.length];omega
  · intro j
    change ended.getWord32 (SignWotsCall.addr j)=BitVec.ofNat 32 (Function.update acc.counters l n j)
    rw [treeCounter l j out.frame,get_ctr_mem argMem]
    by_cases equal:j=l
    · subst j;rw [Function.update_self];exact foundCtr
    · rw [Function.update_of_ne equal,indexOther l j scan equal];exact pre.ctrs j
end ShrincsGolfCandidate.Sparse2928.SignController
#print axioms ShrincsGolfCandidate.Sparse2928.SignController.completed

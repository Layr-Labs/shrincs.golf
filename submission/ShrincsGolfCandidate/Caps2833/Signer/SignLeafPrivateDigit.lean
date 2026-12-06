import ShrincsGolfCandidate.Caps2833.Signer.SignLeafPrivateFrame
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafDigitStore

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain ChainModel
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem transport {s t : MachineState} {xs : List Nat} {n l lf tree : Nat}
    (prior : LeafPrefix.State s xs n l lf tree) (frame : ∀a,Outside a→t.getMem a=s.getMem a) :
    LeafPrefix.State t xs n l lf tree := by
  refine ⟨prior.bounds,prior.canonical,(frame _ (by unfold Outside;decide)).trans prior.header,?_,?_,
    (frame _ (by unfold Outside;decide)).trans prior.transposed⟩
  · intro j
    let k:Fin 23:=⟨j.val,by have :=j.isLt;have :=prior.bounds;omega⟩
    have low:∀ k:Fin 23, Outside (DigitStore.slot k 1) ∧ Outside (DigitStore.slot k 2):=by
      unfold Outside DigitStore.slot;decide +kernel
    exact ⟨(frame _ (low k).1).trans (prior.nodes j).1,(frame _ (low k).2).trans (prior.nodes j).2⟩
  · intro i late
    have ok : ∀ j:Fin 47, Outside (LeafHash.src+BitVec.ofNat 64 (8*j.val)):=by unfold Outside;decide +kernel
    exact (frame _ (ok i)).trans (prior.padding i late)

def slots (k : Fin 23) (x : Word) : Prop :=
  x≠DigitStore.maskAddr ∧ x≠DigitStore.slot k 2 ∧ x≠DigitStore.slot k 1

/-- One complete chronological noncapture digit performs its physical seed read, all n SHA
calls, node projection, bit transposition and the actual last/next-chain branch. -/
theorem one (s : MachineState) (pc:s.pc=0x2410#64) (i : Fin 23552)
    (l lf tree:Nat) (k:Fin 23) (n v len : Nat) (w : Work s l lf tree k) (src : SeedLoad.Source s i)
    (cap : (s.getWord32 (SeedLoad.capAddr s)).zeroExtend 64=BitVec.ofNat 64 n)
    (positive : 0<n) (small : n<70) (bound : v<Logical.ChainSize)
    (value : (s.getMem (SeedLoad.addr i),s.getMem (SeedLoad.addr i+8),s.getMem (SeedLoad.addr i+16))=nodeOf v)
    (out:s.getReg .x23=DigitStore.src) (max:s.getReg .x28=.ofNat 64 len)
    (xs:List Nat) (pr:LeafPrefix.State s xs len l lf tree) (index:xs.length=k.val) (active:k.val<len) :
    SimRun signImage s (chainProgram l tree lf k n 0 v) (53+26*n) (fun u ans z=>
      u.pc=(if k.val+1=len then 0x252c#64 else 0x2410#64) ∧ u.getReg .x30=.ofNat 64 (k.val+1) ∧
      LeafPrefix.State u (xs++[ans.last]) len l lf tree ∧ ans.last<Logical.ChainSize ∧
      (∀ r,r ∉ .x30::registerChanges→u.getReg r=s.getReg r) ∧
      (∀ a,Outside a→slots k a→u.getMem a=s.getMem a) ∧ z=⟨53+26*n,62+167*n,n,n⟩) := by
  have body:=chain_run s pc i l lf tree k n v w src cap positive small bound value
  rw [show 53+26*n=33+26*n+20 by omega]
  apply body.then_steps_var (M:=20)
  rintro t ans fee ⟨here,node,size,frame,reg,mem,rfl⟩ _
  obtain ⟨gr,gm⟩:=unchanged s l lf tree k w reg mem
  have out':t.getReg .x23=DigitStore.src:=(gr _ (by decide)).trans out
  have idx':t.getReg .x30=.ofNat 64 k.val:=(gr _ (by decide)).trans w.index
  have len':t.getReg .x28=.ofNat 64 len:=(gr _ (by decide)).trans max
  have prt:=transport pr gm
  have bits:=LeafPrefix.high_small xs pr.canonical
  rw [index] at bits
  have write:=DigitStore.words t frame.stack out' k idx' ans.last (LeafHash.high xs) node size prt.transposed bits
  have snoc:=prt.snoc (by omega) ans.last size (by dsimp only;simpa only [index] using write)
  obtain ⟨nextReg,branch⟩:=DigitStore.next t
  rw [idx',len'] at branch
  have plus:BitVec.ofNat 64 k.val+1=BitVec.ofNat 64 (k.val+1):= by rw [BitVec.ofNat_add];rfl
  have same:(BitVec.ofNat 64 (k.val+1)==BitVec.ofNat 64 len)=decide (k.val+1=len):=by
    have a:=k.isLt;have q:=pr.bounds.2
    by_cases h:k.val+1=len
    · simp [h]
    · have ne:BitVec.ofNat 64 (k.val+1)≠BitVec.ofNat 64 len:=by
        intro e;have eq:=congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at eq;omega
      rw [beq_eq_false_iff_ne.mpr ne,decide_eq_false h]
  refine ⟨20,20,_,by decide,DigitStore.run t here frame.stack out' k idx',?_,?_,snoc,size,?_,?_,?_⟩
  · simpa only [plus,same,decide_eq_true_eq] using branch
  · exact nextReg.trans (congrArg (·+1) idx' |>.trans plus)
  · intro r hr
    exact (saved_regs t r hr).trans (gr r (fun h=>hr (List.mem_cons_of_mem _ h)))
  · intro a ext neq
    rw [write,if_neg neq.1,if_neg neq.2.1,if_neg neq.2.2,gm a ext]
  · simp [ExecCost.add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

#check one
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private

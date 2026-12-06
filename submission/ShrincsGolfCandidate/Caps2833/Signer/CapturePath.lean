import ShrincsGolfCandidate.Caps2833.Signer.CopyTriple
import ShrincsGolfCandidate.Caps2833.Signer.ForestCanonicalDomain

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
open ShrincsGolf OracleComp OracleSpec ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def location (ch d : Nat) (k : Fin 3) : Word := tap ch d+BitVec.ofNat 64 (8*k.val)
def region (ch start n : Nat) (x : Word) : Prop :=
  ∃i, i<n ∧ ∃ k : Fin 3,x=location ch (start+i) k
def atNode (s : MachineState) (ch d : Nat) : ChainModel.Node :=
  (s.getMem (tap ch d),s.getMem (tap ch d+8),s.getMem (tap ch d+16))
def stored : MachineState → Nat → Nat → List Nat → Prop
 | _,_,_,[] => True
 | s,ch,d,v::vs => atNode s ch d=ChainModel.nodeOf v ∧ stored s ch (d+1) vs

def SavePost (s t : MachineState) (ch d n : Nat) (tree : Word) (ans : ChainResult) (c : ExecCost) :=
  t.pc=0x23c0#64 ∧ (t.getReg .x10,t.getReg .x12,t.getReg .x11)=ChainModel.nodeOf ans.last ∧
  SavingFrame t tree ∧ RegsPreserved clobbered s t ∧
  (∀x,Outside x→¬region ch d n x→t.getMem x=s.getMem x) ∧
  stored t ch d ans.path.tail ∧ c=⟨30*n,171*n,n,n⟩

private theorem nextRegion (ch d n : Nat) (x : Word) :
    region ch d (n+1) x ↔ (∃ k : Fin 3,x=location ch d k) ∨ region ch (d+1) n x := by
  constructor
  · rintro ⟨i,hi,k,hk⟩;cases i with
    | zero=>exact .inl ⟨k,by simpa using hk⟩
    | succ i=>exact .inr ⟨i,by omega,k,by simpa only [show d+1+i=d+(i+1) by omega] using hk⟩
  · rintro (⟨k,hk⟩|⟨i,hi,k,hk⟩)
    · exact ⟨0,by omega,k,by simpa using hk⟩
    · exact ⟨i+1,by omega,k,by simpa only [show d+1+i=d+(i+1) by omega] using hk⟩

private theorem address_eq (ch d e : Nat) (k m : Fin 3) (hc : ch<23) (hd : d<70) (he : e<70)
    (eq : location ch d k=location ch e m) : d=e := by
  have val (j : Nat) (hj : j<70) (s : Fin 3) :
      (location ch j s).toNat=0x30000+24*(70*ch+j)+8*s.val := by
    have hs:=s.isLt
    simp only [location,tap,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have v:=congrArg BitVec.toNat eq
  rw [val d hd k,val e he m] at v
  have hk:=k.isLt
  have hm:=m.isLt
  omega

private theorem later_misses (ch d n : Nat) (hc : ch<23) (out : d+n<70) (k : Fin 3) :
    ¬region ch (d+1) n (location ch d k) := by
  rintro ⟨j,hj,m,hm⟩
  have eq:=address_eq ch d (d+1+j) k m hc (by omega) (by omega) hm
  omega

/-- Each physical store keeps the selected chain's complete list of intermediate nodes.
The initial node is written by the chain prologue before the first SHA round. -/
theorem captureProgram_run (l site lf ch n i v : Nat) (s : MachineState)
    (pr : Saving s (ChainModel.header l lf ch i) (.ofNat 64 site) (ChainModel.nodeOf v) ch (i+1) n)
    (hc : ch<23) (limit : i+n<70) :
    SimRun signImage s (chainProgram l site lf ch n i v) (30*n) (fun t ans c=>
      SavePost s t ch (i+1) n (.ofNat 64 site) ans c ∧ ans.path.head?=some v) := by
  induction n generalizing i v s with
  | zero=>
    rw [chainProgram]
    apply (SimRun.of_steps_val (⟨v,[v]⟩ : ChainResult) (Steps.refl (image:=signImage) s)).conseq (by decide)
    rintro t val c ⟨rfl,rfl,rfl⟩ _
    exact ⟨⟨pr.pc,pr.nodeAt,pr.toSavingFrame,RegsPreserved.refl _ _,fun _ _ _=>rfl,trivial,rfl⟩,rfl⟩
  | succ n ih=>
    have hpc:s.pc=0x24c0#64:=by simpa using pr.pc
    have hash:=saved_chain_round s hpc pr.stack pr.divisor pr.res pr.enabled ch (i+1) hc (by omega) pr.pointer
    rw [saving_query pr,ChainModel.logical_query] at hash
    let cont (ans : BitVec 256) := do
      let tail ← chainProgram l site lf ch n (i+1) (Logical.project 113 ans)
      pure (⟨tail.last,v::tail.path⟩ : ChainResult)
    have full:=hash.bind (m₂:=30*n) (ideal₂:=cont)
      (P₂:=fun t raw _ u val z=>∃tail : ChainResult,val=⟨tail.last,v::tail.path⟩ ∧
        SavePost t u ch (i+1+1) n (.ofNat 64 site) tail z ∧ tail.path.head?=some (Logical.project 113 raw))
      (fun t raw c h _=>by
        obtain ⟨rfl,mem,rfl⟩:=h
        have step:=saved_invariant s raw pr hc (by omega) (by omega)
        rw [ChainModel.header_next,ChainModel.triple_node] at step
        have tailRun:=ih (i+1) (Logical.project 113 raw) _ step (by omega)
        have mapped:=tailRun.map (fun x : ChainResult=>(⟨x.last,v::x.path⟩ : ChainResult))
        rw [map_eq_bind_pure_comp] at mapped
        apply mapped.conseq (by omega)
        rintro u ans z ⟨tail,⟨pr',head⟩,rfl⟩ _
        exact ⟨tail,rfl,pr',head⟩)
    rw [chainProgram]
    apply full.conseq (by omega)
    rintro t ans z ⟨u,raw,c1,c2,⟨rfl,mem,rfl⟩,_,⟨tail,rfl,⟨p,node,fr,regs,ke,values,rfl⟩,head⟩,_,rfl⟩ _
    have same (k : Fin 3) : t.getMem (location ch (i+1) k)=(savedAdvance s raw).getMem (location ch (i+1) k) := by
      apply ke
      · left;unfold location
        have h:=(tap_span ch (i+1) hc (by omega) k).2
        have e:sp.toNat<destination.toNat := by decide
        omega
      · exact later_misses ch (i+1) n hc (by omega) k
    have here : atNode t ch (i+1)=ChainModel.nodeOf (Logical.project 113 raw) := by
      rw [←ChainModel.triple_node]
      unfold atNode
      have h0:=same 0
      have h1:=same 1
      have h2:=same 2
      have v0:t.getMem (tap ch (i+1))=(savedAdvance s raw).getMem (tap ch (i+1)):=by simpa [location] using h0
      rw [v0,show t.getMem (tap ch (i+1)+8)=_ from h1,show t.getMem (tap ch (i+1)+16)=_ from h2]
      exact mem
    refine ⟨⟨p,node,fr,fun r h=>(regs r h).trans ((saved_regs s raw r).trans (advance_registers s raw r h)),?_,?_,?_⟩,rfl⟩
    · intro x outside no
      have h:=(not_or.mp (fun h=>no ((nextRegion ..).2 h)))
      have d0:x≠tap ch (i+1):=fun eq=>h.1 ⟨0,by simpa [location] using eq⟩
      have d1:x≠tap ch (i+1)+8:=fun eq=>h.1 ⟨1,eq⟩
      have d2:x≠tap ch (i+1)+16:=fun eq=>h.1 ⟨2,eq⟩
      exact (ke x outside h.2).trans ((saved_outside s raw ch (i+1) hc (by omega)
        pr.pointer pr.enabled pr.stack pr.divisor pr.res x d0 d1 d2).trans (advance_frame s raw pr.stack x outside))
    · cases form:tail.path with
      | nil=>simp [form] at head
      | cons a xs=>simp [form] at head;subst a;simpa only [List.tail_cons,form,stored] using And.intro here (show stored t ch (i+1+1) xs from by simpa [form] using values)
    · simp [ExecCost.add,Nat.mul_succ,Nat.add_comm]

#print axioms captureProgram_run
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain

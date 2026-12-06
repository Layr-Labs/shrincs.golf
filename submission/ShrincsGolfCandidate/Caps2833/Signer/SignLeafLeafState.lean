import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafLogical

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def slot (r : Reg) : Option Nat := match r with
 | .x8=>some 600 | .x9=>some 592 | .x18=>some 584 | .x19=>some 576
 | .x20=>some 568 | .x21=>some 560 | .x22=>some 552 | .x23=>some 544
 | .x24=>some 536 | .x25=>some 528 | .x26=>some 520 | .x27=>some 512 | _=>none
def Saved (entry s : MachineState) := ∀r o,slot r=some o → s.getMem (sp+BitVec.ofNat 64 o)=entry.getReg r

def Outside (a : Word) : Prop := a.toNat<sp.toNat ∨
    (sp.toNat+608≤a.toNat ∧ (a.toNat<result.toNat ∨ result.toNat+24≤a.toNat))

private theorem frame (u : MachineState) (ss:u.getReg .x2=sp) (out:u.getReg .x6=result)
    (a : Word) (n0:a≠result) (n1:a≠result+8) (n2:a≠result+16) :
    (b2570 (b2540 u)).getMem a=u.getMem a := by
  simp [b2570,b2540,b2570Sym.res,b2540Sym.res,Result.toState_getMem,Result.toState_getReg,
    memEval,Addr.eval,E.eval,RegFile.get,ss,out,result] at n0 n1 n2 ⊢
  simp [n0,n1,n2]

theorem restores (entry u : MachineState) (ss:u.getReg .x2=sp) (out:u.getReg .x6=result)
    (keep:Saved entry u) (r : Reg) (o : Nat) (save:slot r=some o) : (finish u).getReg r=entry.getReg r := by
  let v:=b2570 (b2540 u)
  have vs:v.getReg .x2=sp:=ss
  rw [←keep r o save]
  have size:512≤o ∧ o≤600:=by cases r <;>simp [slot] at save <;>omega
  have neq (k:Nat) (inside:k≤16) : sp+BitVec.ofNat 64 o≠result+BitVec.ofNat 64 k:=by
    intro e
    have q:=congrArg BitVec.toNat e
    simp only [BitVec.toNat_add,sp,result,BitVec.toNat_ofNat] at q
    omega
  have same:=frame u ss out (sp+BitVec.ofNat 64 o) (by exact neq 0 (by decide)) (neq 8 (by decide)) (neq 16 (by decide))
  rw [←same]
  change (b25b0 (b2580 v)).getReg r=v.getMem _
  cases r <;>simp [slot] at save <;>subst o <;>
    simp [b25b0,b2580,b25b0Sym.res,b2580Sym.res,Result.toState_getReg,
      RegFile.get,E.eval,Addr.eval,vs] <;>rfl

abbrev completed (s : MachineState) (ans : BitVec 256) := finish (writeHash (b252c s) ans)

theorem final_state (s : MachineState) (pc:s.pc=0x252c#64) (ss:s.getReg .x2=sp)
    (out:s.getReg .x6=result) (l lf tree : Nat) (ends : List Nat) (bound:ends.length≤23)
    (mem:HashFrame.wordsAt s src 48 (fun i=>(words l lf tree ends)[i.val]?.getD 0)) :
    SimRun signImage s (qQuery (Logical.leafQuery l lf tree ends)) 35
      (fun t ans c=> t=completed s ans ∧ c=⟨35,826,6,1⟩) := by
  let p:=b252c s
  have ps:p.getReg .x10=src:=by change s.getReg .x2+32=src;rw [ss];rfl
  have pd:p.getReg .x12=sp:=ss
  have hq:=HashFrame.query6 p src _ ps rfl (by decide) (by decide) mem
  rw [←pack l lf tree ends bound] at hq
  have hv:=hashArgumentsValid_of p src sp 6 ps rfl pd (by decide) (by decide) (by decide) (by decide) (by decide)
  have stem:=SimRun.steps_then (b252c_steps s pc (by trivial))
    (SimRun.of_hash (b253c_fetch p rfl) rfl hv hq)
  apply stem.then_steps_var (M:=30)
  rintro t ans c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  exact ⟨30,42,completed s ans,by decide,return_steps _ rfl ((writeHash_getReg _ _ _).trans ss)
    ((writeHash_getReg _ _ _).trans out),rfl,rfl⟩

#print axioms restores
#print axioms final_state
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash

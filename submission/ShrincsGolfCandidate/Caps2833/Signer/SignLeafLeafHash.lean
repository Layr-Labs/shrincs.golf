import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle
import ShrincsGolfCandidate.Caps2833.Verify.CarryControl
import ShrincsGolfCandidate.Caps2833.Verify.BootStable

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev sp : Word := 0xdffb30#64
abbrev src : Word := 0xdffb50#64
abbrev result : Word := 0xdffdc8#64
def finish (t : MachineState) := b25b0 (b2580 (b2570 (b2540 t)))

theorem return_steps (t : MachineState) (pc : t.pc=0x2540#64) (ss : t.getReg .x2=sp)
    (out : t.getReg .x6=result) : Steps signImage t 30 42 (finish t) := by
  let u:=b2540 t
  let v:=b2570 u
  let w:=b2580 v
  have usu:u.getReg .x2=sp:=ss
  have us6:u.getReg .x6=result:=out
  have vsp:v.getReg .x2=sp:=ss
  have h1:=b2540_steps t pc (by simp [Result.obligs,b2540Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,out,sp,result] <;> decide)
  have h2:=b2570_steps u rfl (by simp [Result.obligs,b2570Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,usu,us6,sp,result] <;> decide)
  have h3:=b2580_steps v rfl (by simp [Result.obligs,b2580Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,vsp,sp] <;> decide)
  have h4:=b25b0_steps w rfl (by trivial)
  exact ((h1.trans h2).trans h3).trans h4

theorem return_abi (t : MachineState) (ss : t.getReg .x2=sp) :
    (finish t).getReg .x2=0xdffd90#64 ∧ (finish t).pc=(t.getReg .x1 &&& 0xfffffffffffffffe#64) := by
  have base (v : MachineState) : (b25b0 v).getReg .x2=v.getReg .x2+608#64 ∧
       (b25b0 v).pc=(v.getReg .x1 &&& 0xfffffffffffffffe#64):=⟨rfl,rfl⟩
  have rv (u : MachineState) : (b2580 (b2570 (b2540 u))).getReg .x2=u.getReg .x2 ∧
      (b2580 (b2570 (b2540 u))).getReg .x1=u.getReg .x1:=⟨rfl,rfl⟩
  obtain ⟨stack,ret⟩:=base (b2580 (b2570 (b2540 t)))
  rw [(rv t).1,ss] at stack
  rw [(rv t).2] at ret
  exact ⟨stack,ret⟩

private theorem output_words (t : MachineState) (ss : t.getReg .x2=sp) (out : t.getReg .x6=result)
    (res : t.getReg .x7=22193#64) :
    ((finish t).getMem result,(finish t).getMem (result+8),(finish t).getMem (result+16))=
    (t.getMem sp,(t.getMem (sp+8) <<< 16) >>> 16,
       rv64_remu (rv64_remu (t.getMem (sp+24)) 36079#64 * 22193#64 + rv64_remu (t.getMem (sp+16)) 36079#64) 36079#64) := by
  simp [finish,b25b0,b2580,b2570,b2540,b25b0Sym.res,b2580Sym.res,b2570Sym.res,b2540Sym.res,
    Result.toState_getMem,Result.toState_getReg,E.eval,memEval,Addr.eval,BinOp.eval,RegFile.get,ss,out,res,sp,result,rv64_remu]
  <;> rfl

theorem run (s : MachineState) (pc : s.pc=0x252c#64) (ss : s.getReg .x2=sp)
    (out : s.getReg .x6=result) (res : s.getReg .x7=22193#64) (f : Fin 48 → Nat)
    (frame : HashFrame.wordsAt s src 48 f) :
    SimRun signImage s (qQuery (⟨5,BitVec.ofNat 3072 (Logical.packWords (List.ofFn f))⟩:Query)) 35
      (fun t ans c=> (t.getMem result,t.getMem (result+8),t.getMem (result+16))=Projection.triple 48 ans ∧
        t.getReg .x2=0xdffd90#64 ∧ t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64) ∧ c=⟨35,826,6,1⟩) := by
  let p:=b252c s
  have ps:p.getReg .x10=src:=by change s.getReg .x2+32=src;rw [ss];rfl
  have pd:p.getReg .x12=sp:=ss
  have words : HashFrame.wordsAt p src 48 f:=frame
  have input:=HashFrame.query6 p src f ps rfl (by decide) (by decide) words
  have valid:=hashArgumentsValid_of p src sp 6 ps rfl pd (by decide) (by decide) (by decide) (by decide) (by decide)
  have h:=SimRun.steps_then (b252c_steps s pc (by trivial))
    (SimRun.of_hash (b253c_fetch p rfl) rfl valid input)
  apply h.then_steps_var (M:=30)
  rintro t ans c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  let u:=writeHash p ans
  have us:u.getReg .x2=sp:=(writeHash_getReg _ _ _).trans ss
  have u6:u.getReg .x6=result:=(writeHash_getReg _ _ _).trans out
  have u7:u.getReg .x7=22193#64:=(writeHash_getReg _ _ _).trans res
  obtain ⟨reg,ret⟩:=return_abi u us
  have ra:u.getReg .x1=s.getReg .x1:=writeHash_getReg _ _ _
  rw [ra] at ret
  refine ⟨30,42,finish u,by decide,return_steps u rfl us u6,?_,reg,ret,rfl⟩
  obtain ⟨v0,v1,v2,v3⟩:=writeHash_getMem_words p ans
  rw [pd] at v0 v1 v2 v3
  rw [output_words u us u6 u7,show u.getMem sp=_ from v0,show u.getMem (sp+8)=_ from v1,
      show u.getMem (sp+16)=_ from v2,show u.getMem (sp+24)=_ from v3,BitVec.add_comm]
  rfl

#print axioms return_steps
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash

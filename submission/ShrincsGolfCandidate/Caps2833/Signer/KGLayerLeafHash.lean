import ShrincsGolfCandidate.Caps2833.Signer.HtControlBlocksA
import ShrincsGolfCandidate.Caps2833.Verify.CarryControl
import ShrincsGolfCandidate.Caps2833.Verify.BootStable

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev sp : Word := 0xdffc80#64
abbrev src : Word := 0xdffca0#64
abbrev result : Word := 0xdfff28#64
def finish (t : MachineState) := b1988 (b1958 (b1948 (b1918 t)))

theorem return_steps (t : MachineState) (pc : t.pc=0x1918#64) (ss : t.getReg .x2=sp)
    (out : t.getReg .x6=result) : Steps keygenImage t 30 42 (finish t) := by
  let u:=b1918 t
  let v:=b1948 u
  let w:=b1958 v
  have usu:u.getReg .x2=sp:=ss
  have us6:u.getReg .x6=result:=out
  have vsp:v.getReg .x2=sp:=ss
  have h1:=b1918_steps t pc (by simp [Result.obligs,b1918Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,out,sp,result] <;> decide)
  have h2:=b1948_steps u rfl (by simp [Result.obligs,b1948Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,usu,us6,sp,result] <;> decide)
  have h3:=b1958_steps v rfl (by simp [Result.obligs,b1958Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,vsp,sp] <;> decide)
  have h4:=b1988_steps w rfl (by trivial)
  exact ((h1.trans h2).trans h3).trans h4

theorem return_abi (t : MachineState) (ss : t.getReg .x2=sp) :
    (finish t).getReg .x2=0xdffee0#64 ∧ (finish t).pc=(t.getReg .x1 &&& 0xfffffffffffffffe#64) := by
  have base (v : MachineState) : (b1988 v).getReg .x2=v.getReg .x2+608#64 ∧
       (b1988 v).pc=(v.getReg .x1 &&& 0xfffffffffffffffe#64):=⟨rfl,rfl⟩
  have rv (u : MachineState) : (b1958 (b1948 (b1918 u))).getReg .x2=u.getReg .x2 ∧
      (b1958 (b1948 (b1918 u))).getReg .x1=u.getReg .x1:=⟨rfl,rfl⟩
  obtain ⟨stack,ret⟩:=base (b1958 (b1948 (b1918 t)))
  rw [(rv t).1,ss] at stack
  rw [(rv t).2] at ret
  exact ⟨stack,ret⟩

private theorem output_words (t : MachineState) (ss : t.getReg .x2=sp) (out : t.getReg .x6=result)
    (res : t.getReg .x7=22193#64) :
    ((finish t).getMem result,(finish t).getMem (result+8),(finish t).getMem (result+16))=
    (t.getMem sp,(t.getMem (sp+8) <<< 16) >>> 16,
       rv64_remu (rv64_remu (t.getMem (sp+24)) 36079#64 * 22193#64 + rv64_remu (t.getMem (sp+16)) 36079#64) 36079#64) := by
  simp [finish,b1988,b1958,b1948,b1918,b1988Sym.res,b1958Sym.res,b1948Sym.res,b1918Sym.res,
    Result.toState_getMem,Result.toState_getReg,E.eval,memEval,Addr.eval,BinOp.eval,RegFile.get,ss,out,res,sp,result,rv64_remu]
  <;> rfl

theorem run (s : MachineState) (pc : s.pc=0x1904#64) (ss : s.getReg .x2=sp)
    (out : s.getReg .x6=result) (res : s.getReg .x7=22193#64) (f : Fin 48 → Nat)
    (frame : HashFrame.wordsAt s src 48 f) :
    SimRun keygenImage s (qQuery (⟨5,BitVec.ofNat 3072 (Logical.packWords (List.ofFn f))⟩:Query)) 35
      (fun t ans c=> (t.getMem result,t.getMem (result+8),t.getMem (result+16))=Projection.triple 48 ans ∧
        t.getReg .x2=0xdffee0#64 ∧ t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64) ∧ c=⟨35,826,6,1⟩) := by
  let p:=b1904 s
  have ps:p.getReg .x10=src:=by change s.getReg .x2+32=src;rw [ss];rfl
  have pd:p.getReg .x12=sp:=ss
  have words : HashFrame.wordsAt p src 48 f:=frame
  have input:=HashFrame.query6 p src f ps rfl (by decide) (by decide) words
  have valid:=hashArgumentsValid_of p src sp 6 ps rfl pd (by decide) (by decide) (by decide) (by decide) (by decide)
  have h:=SimRun.steps_then (b1904_steps s pc (by trivial))
    (SimRun.of_hash (b1914_fetch p rfl) rfl valid input)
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
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafHash

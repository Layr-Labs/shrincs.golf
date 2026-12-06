import ShrincsGolfCandidate.Caps2833.Forest.WireBound
import ShrincsGolfCandidate.Caps2833.Forest.GateTable

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifiedPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical OracleComp OracleSpec
open F5_2871.Machine.Base F5_2871.Machine.Rv F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
attribute [local irreducible] Wire.decode verifyImage

theorem post_grow {entry t:MachineState} {raw:Wire.Raw} {a b:Nat} {out:Option Verified} {cost:ExecCost}
    (post:verifyForestPostExact entry raw a t out cost) (bound:a≤b) : verifyForestPostExact entry raw b t out cost :=by
  obtain ⟨⟨pc,ra,sp,pk0,pk1,ro,lo,hi,call,v⟩,valid⟩:=post
  exact ⟨⟨pc,ra,sp,pk0,pk1,ro,lo,hi.trans bound,call,v⟩,valid⟩

def afterDecode (d:Decoded) (raw:Wire.Raw) : OracleComp HashSpec (Option Verified) := do
  let some m := Wire.decode d.route raw | return none
  let root ← verifyM d (forestNodes d.route m)
  return some ⟨d,m,root⟩

theorem accepted (entry s:MachineState) (x:BitVec 256) (d:Decoded) (hit:decode x=some d)
    (raw:Wire.Raw) (msg:Message) (input:acceptEntry s x raw msg) (claim:s.getReg .x8=0x1080#64)
    (pre:ExecCost) (pfee:pre.cycles≤1215) (pcb:pre.blocks=1) (pcc:pre.calls=1) (pstep:pre.steps≤pre.cycles)
    (keys:MemEqOutside prefixRanges entry s) :
    SimRun verifyImage s (afterDecode d raw) 69742 (fun t o c=>verifyForestPostExact entry raw 153279 t o (pre.add c)) :=by
  obtain ⟨v,n,b,first,cheap,bound,key0,key1,ro,done⟩:=parse s x d hit raw msg input claim
  have pk0:=key0.trans (keys _ (by decide))
  have pk1:=key1.trans (keys _ (by decide))
  generalize he : Wire.decode d.route raw = mat at done
  cases mat with
  | none =>
    obtain ⟨pc,ra,sp,flag⟩:=done
    simp only [afterDecode,he]
    apply (SimRun.of_steps_val (none : Option Verified) first).conseq (show n≤69742 by omega)
    rintro u o c ⟨eqv,eqo,eqc⟩ _
    subst u o c
    refine ⟨⟨pc,ra,sp,pk0,pk1,(ro_iff v).2 ro,?_,?_,?_,?_,?_⟩,fun _ e=>nomatch e⟩
    · change pre.steps + n≤pre.cycles+b;omega
    · change pre.cycles+b≤153279;omega
    · change pre.calls+0=pre.blocks+0;omega
    · change v.getReg .x10≠0;rw [flag];decide
    · change pre.blocks+0=1;omega
  | some m =>
    let before:=pre.add ⟨n,b,0,0⟩
    have low:before.steps≤before.cycles:=by change pre.steps+n≤pre.cycles+b;omega
    have cc:before.calls=1:=by change pre.calls+0=1;omega
    have cb:before.blocks=1:=by change pre.blocks+0=1;omega
    have tailRun:=VerifiedSuffix.accepted entry v raw x d hit m he done.pc done.stack done.ptr done.claim done.obj
      done.fs done.material ro done.ret pk0 pk1 done.pos before low cc cb
    let pack:=fun root:BitVec 256=>some (Verified.mk d m root)
    have steps:=SimRun.steps_then first (SimRun.map pack tailRun)
    have charge:before.cycles+106268≤153279:=by change pre.cycles+b+106268≤153279;omega
    have cap:n+23946≤69742:=by omega
    simpa only [afterDecode,he,map_eq_bind_pure_comp,Function.comp_def,pack] using steps.conseq cap (by
      rintro t o c ⟨tail,⟨root,⟨ok,_⟩,rfl⟩,_,rfl⟩ _
      rw [←ExecCost.add_assoc]
      exact post_grow ok charge)
#print axioms accepted
end ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifiedPrefix

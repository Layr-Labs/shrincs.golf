import ShrincsGolfCandidate.Caps2833.Forest.VerifyAccepted

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifiedPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical OracleComp OracleSpec
open F5_2871.Machine.Base F5_2871.Machine.Rv F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
attribute [local irreducible] Wire.decode decode verifyImage

def gateOut (s:MachineState) (raw:Wire.Raw) (msg:Message) (t:MachineState) (x:BitVec 256) (c:ExecCost):Prop:=
  MemEqOutside prefixRanges s t ∧ match decode x with
  | none=>verifyForestPostExact s raw 1230 t none c
  | some _=> acceptEntry t x raw msg ∧ t.getReg .x8=0x1080#64 ∧ c.cycles≤1215 ∧ c.calls=1 ∧ c.blocks=1 ∧ c.steps≤c.cycles

def afterAnswer (x:BitVec 256) (raw:Wire.Raw) : OracleComp HashSpec (Option Verified) :=
  match decode x with | none=>pure none | some d=>afterDecode d raw

theorem split_program (raw:Wire.Raw) (msg:Message) : verifyForestM raw msg =
    qQuery (hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg) >>= fun x=>afterAnswer x raw :=by
  unfold verifyForestM
  apply congrArg (fun k:BitVec 256→OracleComp HashSpec (Option Verified)=>qQuery (hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg) >>= k)
  funext x
  cases h:decode x with
  | none => simp only [afterAnswer,h]
  | some d => cases hm:Wire.decode d.route raw <;> simp only [afterAnswer,h,afterDecode,hm]

theorem join (s:MachineState) (raw:Wire.Raw) (msg:Message)
    (gate:SimRun verifyImage s (qQuery (hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg)) 1101 (gateOut s raw msg)) :
    SimRun verifyImage s (verifyForestM raw msg) 70843 (verifyForestPostExact s raw 153279) :=by
  let next:=fun (_:MachineState) (_:BitVec 256) (pre:ExecCost) (t:MachineState) (o:Option Verified) (c:ExecCost)=>
    verifyForestPostExact s raw 153279 t o (pre.add c)
  have both:=gate.bind (ideal₂:=fun x=>afterAnswer x raw) (P₂:=next) (m₂:=69742) (by
    rintro u x pre ⟨frame,branch⟩ _
    cases hd:decode x with
    | none =>
      rw [hd] at branch
      simp only [afterAnswer,hd]
      apply (SimRun.of_steps_val none (Steps.refl (image:=verifyImage) u)).conseq (by decide)
      rintro t o c ⟨eqv,eqo,eqc⟩ _
      subst t o c
      change verifyForestPostExact s raw 153279 u none (pre.add .zero)
      rw [ExecCost.add_zero]
      exact post_grow branch (by decide)
    | some d =>
      rw [hd] at branch
      obtain ⟨input,claim,lim,cc,cb,fuel⟩:=branch
      simpa only [afterAnswer,hd,next] using accepted s u x d hd raw msg input claim pre lim cb cc fuel frame)
  rw [split_program]
  apply both.conseq (show 1101+69742≤70843 by decide)
  rintro t o c ⟨u,x,first,last,_,_,ready,_,rfl⟩ _
  exact ready
#print axioms join
end ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifiedPrefix

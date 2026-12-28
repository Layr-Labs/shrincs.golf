import ShrincsGolfCandidate.Match.Machine.RvsTwins
import ShrincsGolfCandidate.Match.Machine.RvsPaths
import ShrincsGolfCandidate.Match.Machine.RvsChains
import ShrincsGolfCandidate.Match.Machine.RvsHeader
import ShrincsGolfCandidate.Match.Machine.RvsSearch
import ShrincsGolfCandidate.Match.Machine.RvsRead
import ShrincsGolfCandidate.Match.Machine.RvsFOpen
import ShrincsGolfCandidate.Match.Machine.RvsRange
import ShrincsGolfCandidate.Match.Machine.RvsBounds
import ShrincsGolfCandidate.Match.Machine.RvsFields
import ShrincsGolfCandidate.Match.Machine.VerifyOk
import ShrincsGolfCandidate.Match.Machine.S54KgMerged
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final.Blocks
open ShrincsGolf OracleComp OracleSpec
set_option maxRecDepth 8000
variable (b : Blocks)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure)
private theorem trace_eq {β : Type} {R : Riscv.Execution -> β -> Nat -> Nat -> Prop}
    {exec : OracleComp HashSpec Riscv.Execution} {ideal : OracleComp HashSpec β}
    (sim : ExecSim R exec ideal) (h : Hash) : asked h exec=asked h ideal:=by
  induction sim with
  | pure _ => rfl
  | @query_bind _ q f g _ ih =>
    change q :: asked h (f (h q))=q :: asked h (g (h q))
    rw [ih (h q)]
theorem sign_trace (proof : b.Proofs) (h : Hash) (input : ShrincsGolf.Input Red.Sizes69 .sign) :
    asked h ((Top.sub69 layout69 (S54Kg.images69' b.parts.image)).run .sign input) =
      asked h (Bud.pairedIdeal searchP (Bud.againU fullUP) input.1 input.2):=by
  obtain ⟨sk,msg⟩:=input
  unfold Submission.run
  rw [asked_bind,asked_pure,List.append_nil]
  exact trace_eq (b.simulation proof (imgs:=S54Kg.images69' b.parts.image) rfl sk msg) h
theorem sign_halt (proof : b.Proofs) (h : Hash) (input : ShrincsGolf.Input Red.Sizes69 .sign) :
    let imgs:=S54Kg.images69' b.parts.image
    let e:=evalWithAnswerFn h (Riscv.execute (imgs .sign) CYCLE_LIMIT
      (initialState (Top.sub69 layout69 imgs) .sign input))
    let out:=evalWithAnswerFn h (Bud.pairedIdeal searchP (Bud.againU fullUP) input.1 input.2)
    Loop.Done (imgs .sign) e.state out /\ e.exit=(if out.isSome then .success else .failure):=by
  obtain ⟨sk,msg⟩:=input
  exact ((b.simulation proof (imgs:=S54Kg.images69' b.parts.image) rfl sk msg).eval h).2
theorem sign_byteSize : (S54Kg.images69' b.parts.image .sign).byteSize=18212 :=
  b.size
theorem sign_cycles (proof : b.Proofs) (h : Hash) (input : ShrincsGolf.Input Red.Sizes69 .sign) :
    (evalWithAnswerFn h
      ((Top.sub69 layout69 (S54Kg.images69' b.parts.image)).run .sign input)).cycles ≤ Signer.cycleBound :=
  (b.simulation proof (imgs:=S54Kg.images69' b.parts.image) rfl).cycles_le h input
theorem admission : (Top.sub69 layout69 (S54Kg.images69' b.parts.image)).Admission:=by
  refine ⟨show Red.Sizes69.Valid by decide,?_⟩
  intro pr
  cases pr with
  | keygen => exact S54Kg.keygen_valid'
  | sign =>
    have fit : b.parts.Fits:=Signer.parts_fit b.length b.limit b.moved_fits
    have cap:=(b.parts.valid fit).1
    change b.parts.image.Valid Red.Sizes69 layout69
    refine ⟨cap,?_,by decide⟩
    intro buf mem
    simp only [ShrincsGolf.Riscv.layoutBuffers,layout69,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> rw [b.parts.image_base fit] <;> decide
  | verify => exact Survive.verify_valid
theorem sign_all (proof : b.Proofs) : Signer.PairedSignerOk (S54Kg.images69' b.parts.image) :=
  b.sign_ok proof rfl
def StagedOk (imgs : Program -> Riscv.Image) : Program -> Prop
  | .keygen => Top.ProgOkP layout69 imgs .keygen
  | .sign => Signer.PairedSignerOk imgs
  | .verify => Survive.PairedVerifierOk imgs
theorem programs_ok (proof : b.Proofs) : ∀ pr,StagedOk (S54Kg.images69' b.parts.image) pr
  | .keygen => S54Kg.keygen_ok b.parts.image
  | .sign => b.sign_all proof
  | .verify => verify_ok rfl
theorem termination (proof : b.Proofs) :
    (Top.sub69 layout69 (S54Kg.images69' b.parts.image)).Termination :=
  by
    intro h p i
    cases p with
    | keygen => exact (S54Kg.keygen_ok b.parts.image h i).2.2.2
    | sign => exact (b.sign_all proof h i).2.2.2
    | verify =>
      have ok : Survive.PairedVerifierOk (S54Kg.images69' b.parts.image):=verify_ok rfl
      exact (ok h i).2.2.2
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final.Blocks
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
set_option maxRecDepth 8000
def signer : Blocks :=
  ⟨searchCode,twinsCode,rereadCode,fOpenCode,pathsCode,chainsCode,headerCode,
    search_fits,twins_fits,⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    reread_fits,fOpen_fits,paths_fits,chains_fits,
    header_fits.trans (by decide),by decide +kernel⟩
theorem signer_proofs : signer.Proofs :=
  ⟨@search_run,@twins_run,@reread_run,@fOpen_run,@paths_run,@chains_run_at,@header_run,
    @opening_bounds,@fields,@owner_range⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf Riscv OracleComp OracleSpec Loop.Row.Final
set_option maxRecDepth 8000
def signImage : Image:=signer.parts.image
def images69 : Program -> Image:=S54Kg.images69' signImage
def submission69 : Submission:=Top.sub69 layout69 images69
theorem images69_keygen : images69 .keygen=S54Kg.emuKeygenImage:=rfl
theorem images69_sign : images69 .sign=signImage:=rfl
theorem images69_verify : images69 .verify=verifyImage:=rfl
theorem keygen_byteSize : (images69 .keygen).byteSize=2836:=S54Kg.keygen_byteSize' signImage
theorem sign_byteSize : (images69 .sign).byteSize=18212:=signer.size
theorem admission69 : submission69.Admission:=signer.admission
theorem sign_ok : Signer.Simulation images69:=signer.simulation signer_proofs rfl
theorem sign_all : Signer.PairedSignerOk images69:=sign_ok.ok
theorem programs_ok : ∀ p,Blocks.StagedOk images69 p:=signer.programs_ok signer_proofs
theorem sign_cycles (h : Hash) (input : Input Red.Sizes69 .sign) :
    (evalWithAnswerFn h (submission69.run .sign input)).cycles ≤ Signer.cycleBound :=
  signer.sign_cycles signer_proofs h input
theorem sign_trace (h : Hash) (input : Input Red.Sizes69 .sign) :
    S2795.Red.asked h (submission69.run .sign input) =
      S2795.Red.asked h (Bud.pairedIdeal searchP (Bud.againU fullUP) input.1 input.2) :=
  signer.sign_trace signer_proofs h input
theorem sign_halt (h : Hash) (input : Input Red.Sizes69 .sign) :
    let e:=evalWithAnswerFn h (execute signImage CYCLE_LIMIT (initialState submission69 .sign input))
    let out:=evalWithAnswerFn h (Bud.pairedIdeal searchP (Bud.againU fullUP) input.1 input.2)
    Loop.Done signImage e.state out /\ e.exit=(if out.isSome then .success else .failure) :=
  signer.sign_halt signer_proofs h input
theorem verify_byteSize' : (images69 .verify).byteSize=8498:=verify_byteSize
theorem algorithm_bytes :
    (images69 .keygen).byteSize+(images69 .sign).byteSize+(images69 .verify).byteSize=29546:=by
  rw [keygen_byteSize,sign_byteSize,verify_byteSize']
end ShrincsGolfCandidate.S2769.Machine.Survive

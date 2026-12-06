import ShrincsGolfCandidate.Caps2833.Signer.TreeRound

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open private answerBuffer from ShrincsGolfCandidate.Caps2833.Signer.TreeRound
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
theorem final_raw (s:MachineState) (tree:Nat) (f:Fixed s tree) (raw:Logical.Dig) (out:Fin 2048)
    (par:s.getReg .x31=.ofNat 64 out.val) (pos:(answer s raw).pc=0x1760#64) :
    rawAt (finalState s raw) rootBuffer raw :=by
  let u:=answer s raw
  have reg(q:Reg):u.getReg q=(beforeHash s).getReg q:=writeHash_getReg _ _ _
  have ru:rawAt u dst raw:=raw_sha _ raw (answerBuffer _ f.stack)
  obtain ⟨_,begin,ptr,words,_⟩:=deposit u pos ((reg _).trans f.stack) ((reg _).trans f.root)
    out ((reg _).trans par) ((reg _).trans f.stride) ((reg _).trans f.pool) raw ru
  have r20:(b1760 u).getReg .x20=rootBuffer:=(reg .x20).trans f.root
  have r7:(b1760 u).getReg .x7=36079#64:=(reg .x7).trans f.modulus
  have r28:(b1760 u).getReg .x28=22193#64:=(reg .x28).trans f.factor
  obtain ⟨_,_,other,_,_⟩:=place (b1760 u) begin out ptr r20 r7 r28 raw words
  have stable (k:Fin 4):(finalState s raw).getMem (rootBuffer+BitVec.ofNat 64 (8*k.val))=(b1760 u).getMem (rootBuffer+BitVec.ofNat 64 (8*k.val)):=by
    apply other
    let x:=rootBuffer+BitVec.ofNat 64 (8*k.val)
    have top:x.toNat≥0x30000:=by fin_cases k <;>decide +kernel
    have ne(j:Fin 3):x≠arena out.val+BitVec.ofNat 64 (8*j.val):=by intro eq;rw [eq] at top;exact Nat.not_lt_of_ge top (span out j).2
    exact ⟨by simpa using ne 0,ne 1,ne 2⟩
  have q0:(finalState s raw).getMem rootBuffer=(b1760 u).getMem rootBuffer:=by simpa using stable 0
  exact ⟨q0.trans words.1,(stable 1).trans words.2.1,(stable 2).trans words.2.2.1,(stable 3).trans words.2.2.2⟩

#check final_raw
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash

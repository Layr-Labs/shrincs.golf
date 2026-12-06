import ShrincsGolfCandidate.Caps2833.WireQuotaJoinResult
import ShrincsGolfCandidate.Caps2833.WireDecodeQuotaSimplexABI
import ShrincsGolfCandidate.Caps2833.WireDecodeQuotaSimplexABI
import ShrincsGolfCandidate.Caps2833.WireDecodeQuotientMath

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WireQuotaJoin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Cost WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

attribute [local irreducible] ite

theorem run (qfee sfee : Nat) (quot : WireDecodeQuotients.Run qfee) (simplex : WireQuotaSimplex.Run sfee) :
    WireQuota.Run (qfee+327+sfee) := by
  intro p r raw s h
  obtain ⟨u,n,c,su,cb,ur,uf,Q⟩:=quot p r raw s h
  rcases Classical.em (WireDecodeQuotients.under r raw) with caps|caps
  · rw [if_pos caps] at Q
    obtain ⟨bucketInput,pairs⟩:=Q
    let v:=WireDecodeBuckets.baseValue raw r
    obtain ⟨x,nx,cx,ux,xb,xr,xf,S⟩:=WireDecodeBuckets.run p v r u bucketInput
    obtain ⟨t,nt,ct,xt,tb,tr,tf,T⟩:=simplex p (after v (bs r)) r (WireDecodeBuckets.rems r v) x S
    have fr:=((frame_quotient uf).trans (frame_buckets xf)).trans (frame_simplex tf)
    have regs : WireFront.Sys s t := by
      intro reg hr
      have inc : reg∈[Reg.x2,.x3,.x4,.x11] := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
        rcases hr with rfl|rfl|rfl <;> simp
      exact (tr reg hr).trans ((xr reg inc).trans (ur reg hr))
    refine ⟨t,_,_,(su.trans ux).trans xt,by omega,regs,fr,?_⟩
    let finished := decide_end h caps regs fr (preserve_pairs h.lower xf tf pairs) T
    exact finished
  · rw [if_neg caps] at Q
    have bad : ¬WireQuota.valid r raw := fun valid=>caps valid.2
    exact ⟨u,n,c,su,by omega,ur,frame_quotient uf,by rw [if_neg bad];exact Q⟩

theorem decode_spec (qfee sfee : Nat) (budget : qfee+327+sfee≤3663)
    (quot : WireDecodeQuotients.Run qfee) (simplex : WireQuotaSimplex.Run sfee) : DecodeSpec :=
  WireFront.decode_spec_of_quota _ budget (run qfee sfee quot simplex)
#print axioms run
#print axioms decode_spec
end ShrincsGolfCandidate.Caps2833.WireQuotaJoin

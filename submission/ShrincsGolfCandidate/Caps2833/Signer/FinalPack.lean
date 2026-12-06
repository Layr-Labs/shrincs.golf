import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafLength
import ShrincsGolfCandidate.Caps2833.WireLimb

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Signer.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem packed (pack : PackSpec) (s : MachineState) (r : Bool) (m : Material) (pos : Word)
    (pc:s.pc=0x1e10#64) (stk:s.getReg .x2=sp) (ra:s.getMem slot=0x1018#64)
    (constants:constantsAt signImage s) (valid:Valid r m) (position:s.getMem 0x1100#64=pos)
    (route:decide (62*2^30≤pos.toNat)=r) (salt:saltAt s m.salt) (nodes:outputAt s r m) :
    ∃ t k c,Steps signImage s k c t ∧ k≤c ∧ c≤300017 ∧ t.pc=0x1018#64 ∧ t.getReg .x2=0xe00000#64 ∧
      represents t (some (encode r m)) := by
  let u:=b1e10 s
  obtain ⟨entry,atPack,retaddr,stack,_⟩:=pack_entry s pc
  have su:u.getReg .x2=sp:=stack.trans stk
  have ru:u.getReg .x1=0x1e18#64:=retaddr
  have ok:stackOK u:=by
    unfold stackOK
    rw [su,ru]
    decide
  obtain ⟨t,k,c,loop,kc,lim,kept,stat,bytes,frame⟩:=pack u r m pos atPack ok constants valid position route salt nodes
  have st:t.getReg .x2=sp:=(kept.2 .x2 (by decide)).trans su
  have ret:t.getMem slot=0x1018#64:=by
    apply Eq.trans (frame slot ?_) ra
    intro rng member
    change rng ∈ [((u.getReg .x2).toNat-944,(u.getReg .x2).toNat),(80,2920)] at member
    simp only [su,List.mem_cons,List.not_mem_nil,or_false] at member
    obtain rfl|rfl:=member <;> decide
  obtain ⟨finish,pc',sp',status,_,raw⟩:=epilogue t (kept.1.trans retaddr) st ret
  exact ⟨done t,2+k+15,2+c+15,(entry.trans loop).trans finish,by omega,by omega,pc',sp',
    status.trans stat,raw.trans bytes⟩

#print axioms packed
end ShrincsGolfCandidate.Caps2833.Signer.Final

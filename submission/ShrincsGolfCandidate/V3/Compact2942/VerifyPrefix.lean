import ShrincsGolfCandidate.V3.Compact2942.VerifyPrefixModel
import ShrincsGolfCandidate.V3.Compact2942.VerifySelected
import ShrincsGolfCandidate.V3.Compact2942.VerifyPrelude
import ShrincsGolfCandidate.V3.Compact2942.VerifyTail

namespace ShrincsGolfCandidate.V3.Compact2942.VerifyPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon Requests
open VerifyBars (W)
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

private theorem resized {n : Nat} (w : BitVec n) : w.setWidth 64 = W w.toNat :=
  (BitVec.ofNat_toNat 64 w).symm
private theorem groupShift (x : BitVec 22) : (x.setWidth 64 <<< (3:Nat))=W (8*x.toNat) := by
  rw [resized,BitVec.shiftLeft_eq_mul_twoPow]
  change W x.toNat * W 8 = _
  rw [BitVec.ofNat_mul_ofNat,Nat.mul_comm]

theorem recover : Contract := by
  intro answer i m pk s
  let q := Wire.compactView s
  let s₀ := VerifyTail.loaded m pk s
  obtain ⟨mix,group,l0,l1,l2,l3⟩ := VerifyTail.short_fields s
  have c : VerifyMixed.field (s₀.getMem 0xbf8) = W q.counters.mixed.toNat := by
    unfold VerifyMixed.field
    rw [show s₀.getMem 0xbf8=_ from VerifyTail.tail3 m pk s,mix,resized]
  have bits : VerifyRaw.LowBits (s₀.getMem 0xbf0) (s₀.getMem 0xbf8) q.counters := by
    rw [show s₀.getMem 0xbf0=_ from VerifyTail.tail2 m pk s,
      show s₀.getMem 0xbf8=_ from VerifyTail.tail3 m pk s]
    exact ⟨l0.trans (resized _),l1.trans (resized _),l2.trans (resized _),l3.trans (resized _)⟩
  have pc₀ : s₀.pc=0x1000 := initialState_pc VerifyImage.submission .verify (m,pk,s)
  obtain ⟨kp,cp,u,pkb,pcb,pre,which⟩ := VerifyPrelude.run s₀ q.counters pc₀ c bits
  by_cases live : Wire.usable q
  · change Counters.valid q.counters ∧ Wire.inRange (Counters.decode q.counters) at live
    rw [if_pos live] at which
    let sel := VerifyScan.scanOn answer i m (Views.randomizer q.lowNodes) (8*q.group.toNat) 7 0
    obtain ⟨ks,cs,t,qkb,qcb,qn,on,scan,ready⟩ := VerifySelected.run answer i m pk s u which (group.trans (groupShift _))
    change sel.1≤7 at on
    change sel.2≤7 at qn
    have traceBefore : Trace VerifyImage.image answer i s₀ (ks+kp) (cp+cs) sel.2 sel.2 t :=
      Trace.ordinary pre scan
    let raw := Wire.longView.symm (Wire.rebuild q (BitVec.ofNat 3 sel.1))
    have hlive : Wire.usable (Wire.compactView s) := live
    have restored : Wire.restore s (BitVec.ofNat 3 sel.1) = some raw := by unfold Wire.restore Wire.restoreWith; exact if_pos hlive
    have data : VerifyTail.StoreInputs m pk s sel.1 t :=
      ⟨ready.words.w0,ready.words.w1,ready.words.w2,ready.words.w3,ready.counters.c0,
       ready.counters.c1,ready.counters.c2,ready.counters.c3,ready.groupR,ready.jR,
       ready.saved,ready.memory,VerifyTail.Aux.trace traceBefore⟩
    have finish : Steps VerifyImage.image t 67 67 (VerifyBlocks.store.res.toState t) :=
      VerifyBlocks.store_steps t ready.pc ready.buf
    have last := VerifyTail.store_restores restored (by omega : sel.1<8) data
    have output : recoverOn answer i m s=(some raw,sel.2) := by
      change (if Wire.usable q then (Wire.restore s (BitVec.ofNat 3 sel.1),sel.2) else (none,0)) = _
      rw [if_pos (show Wire.usable q from live),restored]
    rw [output]
    refine ⟨67+(ks+kp),(cp+cs)+67,_,by omega,by omega,qn,?_,last⟩
    simpa only [Nat.add_zero] using traceBefore.trans (Trace.ofSteps finish)
  · change ¬(Counters.valid q.counters ∧ Wire.inRange (Counters.decode q.counters)) at live
    rw [if_neg live] at which
    have output : recoverOn answer i m s=(none,0) := if_neg live
    rw [output]
    exact ⟨kp,cp,u,by omega,by omega,by decide,Trace.ofSteps pre,which⟩

end ShrincsGolfCandidate.V3.Compact2942.VerifyPrefix
#print axioms ShrincsGolfCandidate.V3.Compact2942.VerifyPrefix.recover

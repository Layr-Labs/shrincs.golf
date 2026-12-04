import ShrincsGolfCandidate.V3.Compact2943.VerifyPreludeTypes
import ShrincsGolfCandidate.V3.Compact2943.VerifyPacket

namespace ShrincsGolfCandidate.V3.Compact2943.VerifyPrelude
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon VerifyMixed
open VerifyBlocks (entry initial raw)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem run : Contract := by
  intro s p pc hm lo
  let first := entry.res.toState s
  let init := initial.res.toState first
  have entryStep : Steps VerifyImage.image s 1 1 first := VerifyBlocks.entry_steps _ pc
  have initStep := VerifyBlocks.initial_steps first (by rfl)
  have initCost : initial.res.cycles ≤ 60 := by decide
  have initCount : initial.res.steps = 22 := rfl
  obtain ⟨pinit,rank,mid,words,mem,regs⟩ := start first p hm
  have initPath := entryStep.trans initStep
  by_cases good : Counters.valid p
  · obtain ⟨k,c,t,hk,hc,unrank,praw,bars,mids,ws,mems,regss⟩ :=
      grid init p good (pinit.trans (if_pos good)) rank mid _ _ _ _ words
    have decodeStep := VerifyBlocks.raw_steps t praw
    obtain ⟨pend,counters,wend,mend,rend⟩ := VerifyRaw.decode t p good _ _ _ _ ws mids lo bars
    have rawCost : raw.res.cycles ≤ 70 := by decide
    have rawCount : raw.res.steps = 42 := rfl
    have path := (initPath.trans unrank).trans decodeStep
    by_cases allowed : Wire.inRange (Counters.decode p)
    · refine ⟨_,_,_,?_,?_,path,?_⟩
      · omega
      · omega
      rw [if_pos ⟨good,allowed⟩]
      refine ⟨pend.trans (if_pos allowed),counters,wend,?_,?_⟩
      · intro a; exact ((mend a).trans (mems a)).trans (mem a)
      · intro g hg
        have keep : first.getReg g=s.getReg g := by cases g <;> rfl
        exact ((((rend g hg).trans (regss g hg)).trans (regs g hg))).trans keep
    · obtain ⟨endState,halt,fetch,service,status⟩ := VerifyPacket.noAccess _ (pend.trans (if_neg allowed))
      refine ⟨_,_,endState,?_,?_,path.trans halt,?_⟩
      · omega
      · omega
      rw [if_neg (fun h => allowed h.2)]
      exact ⟨fetch,service,status⟩
  · obtain ⟨endState,halt,fetch,service,status⟩ := VerifyPacket.noAccess _ (pinit.trans (if_neg good))
    refine ⟨_,_,endState,?_,?_,initPath.trans halt,?_⟩
    · omega
    · omega
    rw [if_neg (fun h => good h.1)]
    exact ⟨fetch,service,status⟩

end ShrincsGolfCandidate.V3.Compact2943.VerifyPrelude

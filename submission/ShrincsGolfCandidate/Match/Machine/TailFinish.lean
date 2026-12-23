-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the x8/x9 interface of the tail unpacker from our level l (as PR 996): the generator's exit sets x8/x9; the pair install passes its cursor fields.
-- Modified 2026-12-17 (Yukon, rank tables generated at start-up on PR 993): the tail unpacker takes the two address registers (x8, x9) instead of the pair loop's cursor, as in PR 996.
-- Modified 2026-12-16 by PiHiker. Reconstruct the original aligned tables, including all zero padding.
import ShrincsGolfCandidate.Match.Machine.TailStart
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

variable {im : Image} {pc : Word} {s t u : MachineState}

theorem followed {a b : Nat} (f : MemEqOutside [(a,b)] s t) (g : ∀ q, u.getMem q = t.getMem q) :
    MemEqOutside [(a,b)] s u := fun q h => (g q).trans (f q h)

theorem install (hc : CodeAt im pc code) (hp : s.pc = pc)
    (hx8 : s.getReg .x8 = W 0xfffc90) (hx9 : s.getReg .x9 = W 0xfff7b0)
    (ld : DataAt packed 0xfffc90 s) :
    ∃ t, Steps im s 976 976 t ∧ t.pc = pc+128 ∧ DataAt layout 0xfff7b0 t ∧
      MemEqOutside [(0xfff7b0,0x1000000)] s t := by
  unfold packed at ld
  obtain ⟨l,x⟩ := DpBoot.split_data (b:=0xfffc98) ld (by rw [hlimit]) (by rw [hlimit])
  obtain ⟨d,y⟩ := DpBoot.split_data (b:=0xfffd48) x (by rw [hdivs]) (by rw [hdivs])
  obtain ⟨m,z⟩ := DpBoot.split_data (b:=0xffff88) y (by rw [hmeta]) (by rw [hmeta])
  have h := placed hc
  obtain ⟨s1,t1,p1,r1,d1,f1⟩ := first_run h.first hp hx8 hx9 l
  have d' := keep d f1 (by rw [hdivs];decide) (by right;decide)
  obtain ⟨s2,t2,p2,r2,w2,f2⟩ := repeat_run .spread h.expand 43
    (a:=0xfffc90) (d:=0xfff7c0) (e:=0xfffa70) p1 r1
    (by unfold Enough;decide) (by decide) (by decide) (by decide) (by decide)
  rw [BitVec.add_assoc] at p2
  have d2 := spread_data d' w2
  obtain ⟨a3,u3,q3,b3,m3⟩ := toMeta_run h.metaArgs p2 r2
  rw [BitVec.add_assoc] at q3
  have g2 := followed f2 m3
  have h2 := merge f1 g2 (by decide) (by decide)
  have m' := keep m h2 (by rw [hmeta];decide) (by right;decide)
  obtain ⟨s3,t3,p3,r3,w3,f3⟩ := repeat_run .copy h.ten 72
    (a:=0xfffd48) (d:=0xfffa70) (e:=0xfffcb0) q3 b3
    (by unfold Enough;decide) (by decide) (by decide) (by decide) (by decide)
  rw [BitVec.add_assoc] at p3
  have d3 := copy_data hmeta m' w3
  obtain ⟨a4,u4,q4,b4,m4⟩ := toGap_run h.gapArgs p3 r3
  rw [BitVec.add_assoc] at q4
  have g3 := followed f3 m4
  have h3 := merge h2 g3 (by decide) (by decide)
  obtain ⟨s4,t4,p4,r4,w4,f4⟩ := repeat_run .clear h.gap 17
    (a:=0xffff88) (d:=0xfffcb0) (e:=0xfffd38) q4 b4
    (by unfold Enough;decide) (by decide) (by decide) (by decide) (by decide)
  rw [BitVec.add_assoc] at p4
  have d4 := clear_data w4
  obtain ⟨a5,u5,q5,b5,m5⟩ := toRound_run h.roundArgs p4 r4
  rw [BitVec.add_assoc] at q5
  have g4 := followed f4 m5
  have h4 := merge h3 g4 (by decide) (by decide)
  have z' := keep z h4 (by rw [hrnd];decide) (by right;decide)
  obtain ⟨s5,t5,p5,r5,w5,f5⟩ := repeat_run .copy h.rows 15
    (a:=0xffff88) (d:=0xfffd38) (e:=0xfffdb0) q5 b5
    (by unfold Enough;decide) (by decide) (by decide) (by decide) (by decide)
  rw [BitVec.add_assoc] at p5
  have d5 := copy_data hrnd z' w5
  obtain ⟨a6,u6,q6,b6,m6⟩ := toZeros_run h.zeroArgs p5 r5
  rw [BitVec.add_assoc] at q6
  have g5 := followed f5 m6
  have h5 := merge h4 g5 (by decide) (by decide)
  obtain ⟨s6,t6,p6,r6,w6,f6⟩ := repeat_run .clear h.finalPad 74
    (a:=0x1000000) (d:=0xfffdb0) (e:=0x1000000) q6 b6
    (by unfold Enough;decide) (by decide) (by decide) (by decide) (by decide)
  rw [BitVec.add_assoc] at p6
  have d6 := clear_data w6
  refine ⟨s6,Steps.trans t1 (Steps.trans t2 (Steps.trans u3 (Steps.trans t3 (Steps.trans u4 (Steps.trans t4 (Steps.trans u5 (Steps.trans t5 (Steps.trans u6 (t6))))))))),p6,?_,merge h5 f6 (by decide) (by decide)⟩
  have d5' : DataAt rounds 0xfffd38 a6 := fun i hi => (m6 _).trans (d5 i hi)
  have z5 := keep d5' f6 (by rw [hrnd];decide) (by left;rw [hrnd])
  have y5 := joinData z5 d6 (by rw [hrnd]) (by rw [hrnd])
  have d4' : DataAt (List.replicate 136 0) 0xfffcb0 a5 := fun i hi => (m5 _).trans (d4 i hi)
  have k4 := merge g5 f6 (by decide) (by decide)
  have z4 := keep d4' k4 (by rw [List.length_replicate];decide) (by left;rw [List.length_replicate])
  have y4 := joinData z4 y5 (by rw [List.length_replicate]) (by rw [List.length_replicate])
  have d3' : DataAt infoBlock 0xfffa70 a4 := fun i hi => (m4 _).trans (d3 i hi)
  have k3 := merge g4 k4 (by decide) (by decide)
  have z3 := keep d3' k3 (by rw [hmeta];decide) (by left;rw [hmeta])
  have y3 := joinData z3 y4 (by rw [hmeta]) (by rw [hmeta])
  have d2' : DataAt (part 17) 0xfff7c0 a3 := fun i hi => (m3 _).trans (d2 i hi)
  have k2 := merge g3 k3 (by decide) (by decide)
  have z2 := keep d2' k2 (by rw [hwide];decide) (by left;rw [hwide])
  have y2 := joinData z2 y3 (by rw [hwide]) (by rw [hwide])
  have k1 := merge g2 k2 (by decide) (by decide)
  have z1 := keep d1 k1 (by rw [htop];decide) (by left;rw [htop])
  have y1 := joinData z1 y2 (by rw [htop]) (by rw [htop])
  exact y1

end ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail

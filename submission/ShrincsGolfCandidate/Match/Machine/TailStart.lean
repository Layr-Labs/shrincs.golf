-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the x8/x9 interface of the tail unpacker from our level l (as PR 996): the generator's exit sets x8/x9; the pair install passes its cursor fields.
-- Modified 2026-12-17 (Yukon, rank tables generated at start-up on PR 993): the head of the tail unpacker takes the two address registers (x8, x9) instead of the pair loop's cursor, as in PR 996, so that the signer can reach it from the rank generator.
-- Modified 2026-12-16 by PiHiker. Link the five suffix loops and their register setup.
import ShrincsGolfCandidate.Match.Machine.TailData
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

def code := headCode ++ divsCode ++ toMetaCode ++ copyCode ++ toGapCode ++ clearCode ++
  toRoundCode ++ copyCode ++ toZerosCode ++ clearCode

theorem code_len : code.length = 32 := rfl

structure Here (im : Image) (pc : Word) : Prop where
  first : CodeAt im pc headCode
  expand : CodeAt im (pc+20) divsCode
  metaArgs : CodeAt im (pc+44) toMetaCode
  ten : CodeAt im (pc+52) copyCode
  gapArgs : CodeAt im (pc+72) toGapCode
  gap : CodeAt im (pc+76) clearCode
  roundArgs : CodeAt im (pc+88) toRoundCode
  rows : CodeAt im (pc+92) copyCode
  zeroArgs : CodeAt im (pc+112) toZerosCode
  finalPad : CodeAt im (pc+116) clearCode

variable {im : Image} {pc : Word} {s t : MachineState}

theorem placed (h : CodeAt im pc code) : Here im pc :=
  ⟨by have t := CodeAt.sub h 0 5 (by decide)
      rw [show pc+BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at t
      exact t,
   CodeAt.sub h 5 6 (by decide),CodeAt.sub h 11 2 (by decide),CodeAt.sub h 13 5 (by decide),
   CodeAt.sub h 18 1 (by decide),CodeAt.sub h 19 3 (by decide),CodeAt.sub h 22 1 (by decide),
   CodeAt.sub h 23 5 (by decide),CodeAt.sub h 28 1 (by decide),CodeAt.sub h 29 3 (by decide)⟩

shrincs_block headBlock := symRun {} headCode 0x1000#64 6

theorem first_run (h : CodeAt im pc headCode) (hp : s.pc = pc)
    (hx8 : s.getReg .x8 = W 0xfffc90) (hx9 : s.getReg .x9 = W 0xfff7b0)
    (x : DataAt limit 0xfffc90 s) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+20 ∧ Args t 0xfffc90 0xfff7c0 0xfffa70 ∧
      DataAt (part 16) 0xfff7b0 t ∧ MemEqOutside [(0xfff7b0,0xfff7c0)] s t := by
  have step := symRun_reloc headBlock rfl h s hp (by
    simp only [Result.obligs,headBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hx8,hx9]
    decide)
  let p := headBlock.res.pc.eval s + (pc-0x1000#64)
  let t := headBlock.res.st.toState s p
  refine ⟨t,step,bv_reloc_pc0 _ 20,⟨hx8,?_,?_⟩,?_,?_⟩
  · change s.getReg .x9 + 16#64 = _
    rw [hx9]
    rfl
  · change s.getReg .x9 + 704#64 = _
    rw [hx9]
    rfl
  · intro i hi
    rw [htop] at hi
    have h0 := x 0 (by rw [hlimit];decide)
    have h' : i=0 ∨ i=1 := by omega
    rw [show t = headBlock.res.st.toState s p from rfl,SymState.toState_getMem]
    rcases h' with rfl | rfl <;>
      simp only [headBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,hx9,hx8,BitVec.add_zero]
    · exact h0
    · rfl
  · apply region s p .x9 hx9 (len:=16) (by decide)
    intro kv hk
    simp only [headBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨8,by decide,rfl⟩
    · exact ⟨0,by decide,rfl⟩

shrincs_block toMetaBlock := symRun {} toMetaCode 0x1000#64 3

theorem toMeta_run (h : CodeAt im pc toMetaCode) (hp : s.pc = pc)
    (r : Args s 0xfffd3c 0xfffa70 0xfffa70) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ Args t 0xfffd48 0xfffa70 0xfffcb0 ∧
      ∀ q, t.getMem q = s.getMem q := by
  have step := symRun_reloc toMetaBlock rfl h s hp trivial
  let p := toMetaBlock.res.pc.eval s + (pc-0x1000#64)
  let t := toMetaBlock.res.st.toState s p
  refine ⟨t,step,bv_reloc_pc0 _ 8,⟨?_,r.dst,?_⟩,fun _ => rfl⟩
  · change s.getReg .x8 + 12#64 = _
    rw [r.src]
    rfl
  · change s.getReg .x9 + 576#64 = _
    rw [r.dst]
    rfl

shrincs_block toGapBlock := symRun {} toGapCode 0x1000#64 2

theorem toGap_run (h : CodeAt im pc toGapCode) (hp : s.pc = pc)
    (r : Args s 0xffff88 0xfffcb0 0xfffcb0) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+4 ∧ Args t 0xffff88 0xfffcb0 0xfffd38 ∧
      ∀ q, t.getMem q = s.getMem q := by
  have step := symRun_reloc toGapBlock rfl h s hp trivial
  let p := toGapBlock.res.pc.eval s + (pc-0x1000#64)
  let t := toGapBlock.res.st.toState s p
  refine ⟨t,step,bv_reloc_pc0 _ 4,⟨r.src,r.dst,?_⟩,fun _ => rfl⟩
  · change s.getReg .x9 + 136#64 = _
    rw [r.dst]
    rfl

shrincs_block toRoundBlock := symRun {} toRoundCode 0x1000#64 2

theorem toRound_run (h : CodeAt im pc toRoundCode) (hp : s.pc = pc)
    (r : Args s 0xffff88 0xfffd38 0xfffd38) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+4 ∧ Args t 0xffff88 0xfffd38 0xfffdb0 ∧
      ∀ q, t.getMem q = s.getMem q := by
  have step := symRun_reloc toRoundBlock rfl h s hp trivial
  let p := toRoundBlock.res.pc.eval s + (pc-0x1000#64)
  let t := toRoundBlock.res.st.toState s p
  refine ⟨t,step,bv_reloc_pc0 _ 4,⟨r.src,r.dst,?_⟩,fun _ => rfl⟩
  · change s.getReg .x9 + 120#64 = _
    rw [r.dst]
    rfl

shrincs_block toZerosBlock := symRun {} toZerosCode 0x1000#64 2

theorem toZeros_run (h : CodeAt im pc toZerosCode) (hp : s.pc = pc)
    (r : Args s 0x1000000 0xfffdb0 0xfffdb0) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+4 ∧ Args t 0x1000000 0xfffdb0 0x1000000 ∧
      ∀ q, t.getMem q = s.getMem q := by
  have step := symRun_reloc toZerosBlock rfl h s hp trivial
  let p := toZerosBlock.res.pc.eval s + (pc-0x1000#64)
  let t := toZerosBlock.res.st.toState s p
  refine ⟨t,step,bv_reloc_pc0 _ 4,⟨r.src,r.dst,?_⟩,fun _ => rfl⟩
  · change s.getReg .x9 + 592#64 = _
    rw [r.dst]
    rfl

end ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail

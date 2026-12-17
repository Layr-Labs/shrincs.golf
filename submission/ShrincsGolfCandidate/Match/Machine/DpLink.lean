-- Modified 2026-12-16 (Yukon, link P7): packer emit64 helper moved into the dead hole at 0x2440 (continues the hole fills of links P1/P5); base Yukon link P6 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P6): packer muladd helper moved into the route-code nop hole at 0x651c, idea from zereraz submission 8ff7dc82; base Yukon link P5 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P5): two sign boot routines moved into unreachable holes; base Yukon link P4 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P2): boot row calls of the signer tables run as two counted loops; base Yukon link P1 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
import ShrincsGolfCandidate.Match.Machine.DpInstall

/-! # Chain the two signer initializers and reenter the unchanged program -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


def entry := 0x3380706f#32
def rear := 0x9dcf906f#32

/-- Replace the entry word and preserve the PC of the NTT code. -/
def program (im : Image) (_pre : List Byte) : Image :=
  ⟨entry :: (im.code.drop 1 ++ driver rear ++ synthCode),SigWindow.src ++ RankBoot.compact⟩

variable {im : Image} {pre : List Byte}

theorem code_at {p : Word} {ws : List (BitVec 32)}
    (hc : CodeAt im p ws) (lo : 0x1004 ≤ p.toNat) : CodeAt (program im pre) p ws := by
  have h := packed_code (entry:=entry) (back:=rear) (suffix:=pre) hc lo
  obtain ⟨l,a,e,f⟩ := h
  refine ⟨l,a,e,?_⟩
  change ws <+: ((entry :: (im.code.drop 1 ++ driver rear)) ++ synthCode).drop _
  rw [List.drop_append]
  exact f.trans (List.prefix_append _ _)

/-- Link P5: the shared boot routines live in the runtime image and keep their PCs. -/
theorem engine_lift (e : Engine im) : Engine (program im pre) :=
  ⟨code_at e.scan (by decide),code_at e.exit (by decide),code_at e.row (by decide),
   code_at e.take (by decide),code_at e.copy (by decide),code_at e.done (by decide)⟩

theorem program_length (len : im.code.length = 7238) :
    (program im pre).code.length = 7495 := by
  simp only [program,List.length_cons,List.length_append,List.length_drop,
    len,driver_length,synth_length]

theorem program_at (len : im.code.length = 7238) (eng : Engine im) :
    CodeAt (program im pre) 0x1000 [entry] ∧
    CodeAt (program im pre) 0x8118 (driver rear) ∧ Schedule (program im pre) := by
  have body : (entry :: im.code.drop 1).length = 7238 := by
    rw [List.length_cons,List.length_drop,len]
  refine ⟨?_,?_,schedule ?_ (engine_lift eng)⟩
  · apply CodeAt.of_append (pre:=[]) (post:=im.code.drop 1 ++ driver rear ++ synthCode)
    · rfl
    · rfl
    · decide
  · apply CodeAt.of_append (pre:=entry :: im.code.drop 1) (post:=synthCode)
    · simp only [program,List.cons_append,List.append_assoc]
    · rw [body];rfl
    · rw [body,driver_length];decide
  · apply CodeAt.of_append (pre:=(entry :: im.code.drop 1) ++ driver rear) (post:=[])
    · simp only [program,List.append_nil,List.cons_append]
    · rw [List.length_append,body,driver_length];rfl
    · rw [List.length_append,body,driver_length,synth_length];decide

private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)

abbrev setupSteps := NttBoot.bootSteps + synthSteps
abbrev setupCycles := NttBoot.bootCycles + synthSteps

theorem startup {s : MachineState} (len : im.code.length = 7238) (eng : Engine im)
    (np : pre.length = 4896) (full : pre ++ FoldStream.dst = SigWindow.dst)
    (hp : s.pc = 0x1000) (hr : s.getReg .x2 = W 0xffe540)
    (empty : Blank s) (ld : DataAt (SigWindow.src ++ RankBoot.compact) 0xffe540 s) :
    ∃ t steps cost, Steps (program im pre) s steps cost t ∧
      steps ≤ setupSteps ∧ cost ≤ setupCycles ∧
      t.pc = 0x13dc ∧ t.getReg .x2 = W 0xfe05f0 ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ (pre ++ FoldStream.dst ++ tables ++ fixedTail)) 0xfe05f0 t ∧
      MemEqOutside [(0xfe05f0,0x1000000)] s t := by
  obtain ⟨hf,hc,h⟩ := program_at (pre:=pre) len eng
  let u := s.setPC 0x8338
  have dec : decodeInstruction entry = some (.base (.JAL .x0 29496#21)) := rfl
  have su : Steps (program im pre) s 1 1 u :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp];rfl)
  obtain ⟨v,uv,vp,vr,vz,vd,vm⟩ := restore (s:=u) h rfl hr empty ld np full
  obtain ⟨x,i,c,vx,hi,hc',xp,xr,xd,xm⟩ :=
    install (s:=v) (a:=0xfe05f0) (suffix:=pre ++ FoldStream.dst ++ tables ++ fixedTail) hc sg_jumps.rear vp vr (by decide)
      (by rw [List.length_append,List.length_append,List.length_append,np,FoldStream.dst_len,table_bytes,tail_len];decide) vz vd
  refine ⟨x,_,_,(su.trans uv).trans vx,?_,?_,xp,xr,xd,?_⟩
  · unfold setupSteps synthSteps bootSteps;omega
  · unfold setupCycles synthSteps bootCycles;omega
  · intro q hq
    exact (xm q (by simp at hq ⊢;omega)).trans (vm q hq)

end ShrincsGolfCandidate.S2769.Machine.DpBoot

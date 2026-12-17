-- Modified 2026-12-17 (Yukon, link Q5 = our P2+P4 ported): signer row-call block as counted loops; base Yukon link Q4 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q4 = our P7 ported): packer emit64 helper moved into the dead hole at 0x2440; base Yukon link Q3 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q3 = our P6 ported): packer muladd helper moved into the route-code nop hole at 0x651c, idea from zereraz submission 8ff7dc82; base Yukon link Q2 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q2 = our P5 ported): two sign boot routines moved into unreachable holes; base Yukon link Q1 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q1 = our P1 ported): never-executed sign nops filled with relocated code; base Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 (Yukon, packed data): the data segment is stored packed; the entry word jumps to an unpacking stage appended to the code, which rebuilds the old segment and continues at the first initializer.
-- Modified 2026-12-16 (Yukon, two unpack passes): the stage unpacks the 1050 table words and the rank stream separately and continues after the prefix step's slot.
import ShrincsGolfCandidate.Match.Machine.DpInstall
import ShrincsGolfCandidate.Match.Machine.LzSgTab

/-! # Chain the two signer initializers and reenter the unchanged program -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


def entry := 0x4f40706f#32
def rear := 0x9dcf906f#32

/-- Replace the entry word and preserve the PC of the NTT code.  The data segment is the
packed form of `SigWindow.dst` followed by the packed form of `RankBoot.compact`; the
unpacking stage follows the initializer. -/
def program (im : Image) (_pre : List Byte) : Image :=
  ⟨entry :: (im.code.drop 1 ++ driver rear ++ (synthCode ++ LzSg.stage)),LzSg.data⟩

variable {im : Image} {pre : List Byte}

theorem code_at {p : Word} {ws : List (BitVec 32)}
    (hc : CodeAt im p ws) (lo : 0x1004 ≤ p.toNat) : CodeAt (program im pre) p ws := by
  have h := packed_code (entry:=entry) (back:=rear) (suffix:=pre) hc lo
  obtain ⟨l,a,e,f⟩ := h
  refine ⟨l,a,e,?_⟩
  change ws <+: ((entry :: (im.code.drop 1 ++ driver rear)) ++ (synthCode ++ LzSg.stage)).drop _
  rw [List.drop_append]
  exact f.trans (List.prefix_append _ _)

/-- Link Q2 (our P5): the shared boot routines live in the runtime image and keep their PCs. -/
theorem engine_lift (e : Engine im) : Engine (program im pre) :=
  ⟨code_at e.scan (by decide),code_at e.exit (by decide),code_at e.row (by decide),
   code_at e.take (by decide),code_at e.copy (by decide),code_at e.done (by decide)⟩

theorem program_length (len : im.code.length = 7238) :
    (program im pre).code.length = 7521 := by
  simp only [program,List.length_cons,List.length_append,List.length_drop,
    len,driver_length,synth_length,LzSg.stage_length]

theorem program_at (len : im.code.length = 7238) (eng : Engine im) :
    CodeAt (program im pre) 0x1000 [entry] ∧
    CodeAt (program im pre) 0x8118 (driver rear) ∧ Schedule (program im pre) ∧
    CodeAt (program im pre) 0x84f4 LzSg.stage := by
  have body : (entry :: im.code.drop 1).length = 7238 := by
    rw [List.length_cons,List.length_drop,len]
  refine ⟨?_,?_,schedule ?_ (engine_lift eng),?_⟩
  · apply CodeAt.of_append (pre:=[])
      (post:=im.code.drop 1 ++ driver rear ++ (synthCode ++ LzSg.stage))
    · rfl
    · rfl
    · decide
  · apply CodeAt.of_append (pre:=entry :: im.code.drop 1) (post:=synthCode ++ LzSg.stage)
    · simp only [program,List.cons_append,List.append_assoc]
    · rw [body];rfl
    · rw [body,driver_length];decide
  · apply CodeAt.of_append (pre:=(entry :: im.code.drop 1) ++ driver rear) (post:=LzSg.stage)
    · simp only [program,List.cons_append,List.append_assoc]
    · rw [List.length_append,body,driver_length];rfl
    · rw [List.length_append,body,driver_length,synth_length];decide
  · apply CodeAt.of_append (pre:=(entry :: im.code.drop 1) ++ driver rear ++ synthCode)
      (post:=[])
    · simp only [program,List.append_nil,List.cons_append,List.append_assoc]
    · rw [List.length_append,List.length_append,body,driver_length,synth_length];rfl
    · rw [List.length_append,List.length_append,body,driver_length,synth_length,
        LzSg.stage_length];decide

private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)

abbrev setupSteps := NttBoot.bootSteps + synthSteps + LzSg.stageSteps
abbrev setupCycles := NttBoot.bootCycles + synthSteps + LzSg.stageSteps

theorem startup {s : MachineState} (len : im.code.length = 7238) (eng : Engine im)
    (np : pre.length = 4896) (full : pre ++ FoldStream.dst = SigWindow.dst)
    (hp : s.pc = 0x1000) (hr0 : s.getReg .x2 = W 0xffeee0)
    (empty0 : Blank s) (ld0 : DataAt LzSg.data 0xffeee0 s)
    (hz : ∀ a : Word, 0xff2970 ≤ a.toNat → (a.toNat < 0xffeee0 ∨ 0x1000000 ≤ a.toNat) →
      s.getMem a = 0#64) :
    ∃ t steps cost, Steps (program im pre) s steps cost t ∧
      steps ≤ setupSteps ∧ cost ≤ setupCycles ∧
      t.pc = 0x13dc ∧ t.getReg .x2 = W 0xfe05f0 ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ (pre ++ FoldStream.dst ++ tables ++ fixedTail)) 0xfe05f0 t ∧
      MemEqOutside [(0xfe05f0,0x1000000)] s t := by
  obtain ⟨hf,hc,h,hs⟩ := program_at (pre:=pre) len eng
  let u0 := s.setPC 0x84f4
  have dec : decodeInstruction entry = some (.base (.JAL .x0 29940#21)) := rfl
  have su0 : Steps (program im pre) s 1 1 u0 :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp];rfl)
  obtain ⟨u,k,hk,uk,up,ld,lc,um⟩ :=
    LzSg.run hs (CodeAt.sub h.prepare 0 3 (by decide))
      SigWindow.dst_len dst_match RankBoot.compact_len comp_match u0 rfl
      (MachineState.getReg_setPC.trans hr0)
      (fun i hi => MachineState.getMem_setPC.trans (ld0 i hi))
      (fun a lo hi => MachineState.getMem_setPC.trans (hz a lo hi))
  have hk' : k ≤ 119310 := hk
  have su : Steps (program im pre) s (1+k) (1+k) u := su0.trans uk
  have um' (q : Word) (hq : q.toNat < 0xff2970 ∨ 0x1000000 ≤ q.toNat) :
      u.getMem q = s.getMem q :=
    (um q (by simp;omega)).trans MachineState.getMem_setPC
  have empty : Blank u := by
    intro q lq uq
    exact (um' (W q) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)];omega))).trans (empty0 q lq uq)
  obtain ⟨v,uv,vp,vr,vz,vd,vm⟩ := restore (s:=u) h up empty ld lc np full
  obtain ⟨x,i,c,vx,hi,hc',xp,xr,xd,xm⟩ :=
    install (s:=v) (a:=0xfe05f0) (suffix:=pre ++ FoldStream.dst ++ tables ++ fixedTail) hc sg_jumps.rear vp vr (by decide)
      (by rw [List.length_append,List.length_append,List.length_append,np,FoldStream.dst_len,table_bytes,tail_len];decide) vz vd
  refine ⟨x,_,_,(su.trans uv).trans vx,?_,?_,xp,xr,xd,?_⟩
  · unfold setupSteps synthSteps bootSteps LzSg.stageSteps;omega
  · unfold setupCycles synthSteps bootCycles LzSg.stageSteps;omega
  · intro q hq
    have out : q.toNat < 0xfe05f0 ∨ 0x1000000 ≤ q.toNat := hq _ (List.mem_cons_self ..)
    exact (xm q (by simp at hq ⊢;omega)).trans ((vm q hq).trans (um' q (by omega)))

end ShrincsGolfCandidate.S2769.Machine.DpBoot

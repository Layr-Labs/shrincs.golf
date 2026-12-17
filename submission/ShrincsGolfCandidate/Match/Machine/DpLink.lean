-- Modified 2026-12-17 (Yukon, link R4 = our P7 ported): packer emit64 helper moved into the dead hole at 0x2440; base Yukon link R3 on PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link R3 = our P6 ported): packer muladd helper moved into the route-code nop hole at 0x651c, idea from zereraz submission 8ff7dc82; base Yukon link R2 on PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link R2 = our P5 ported): two sign boot routines moved into unreachable holes; base Yukon link R1 on PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link R1 = our P1 ported): never-executed sign nops filled with relocated code; base PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. Share the signer conversion loop and fit two startup routines in the released slots.
-- PiHiker, 2026-12-16. Expand the signer prefix in place before the existing data loader.
-- PiHiker, 2026-12-16. Pack the route operands into a single LUI and share the decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
import ShrincsGolfCandidate.Match.Machine.LzSigner

/-! # Chain the two signer initializers and reenter the unchanged program -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


def entry := 0x7a40006f#32
def rear := 0xd71ff06f#32

/-- The executable prefix contains the conversion, NTT and tape routines.
Only the DP generator needs an appended region. -/
def program (im : Image) (_pre : List Byte) : Image :=
  ⟨entry :: (im.code.drop 1 ++ synthCode),SignerTape.diskData⟩

variable {im : Image} {pre : List Byte}

theorem code_at {p : Word} {ws : List (BitVec 32)}
    (hc : CodeAt im p ws) (lo : 0x1004 ≤ p.toNat) : CodeAt (program im pre) p ws := by
  obtain ⟨l,al,end',h⟩ := hc
  refine ⟨l,al,end',?_⟩
  let j := (p.toNat-0x1000)/4
  have e : (p.toNat-0x1000)/4 = (j-1)+1 := by unfold j; omega
  change ws <+: (entry :: (im.code.drop 1 ++ synthCode)).drop _
  rw [e,List.drop_succ_cons,List.drop_append,List.drop_drop,
    show 1+(j-1) = (p.toNat-0x1000)/4 by unfold j; omega]
  exact h.trans (List.prefix_append _ _)

/-- Link R2 (our P5): the shared boot routines live in the runtime image and keep their PCs. -/
theorem engine_lift (e : Engine im) : Engine (program im pre) :=
  ⟨code_at e.scan (by decide),code_at e.exit (by decide),code_at e.row (by decide),
   code_at e.take (by decide),code_at e.copy (by decide),code_at e.done (by decide)⟩

theorem program_length (len : im.code.length = 6958) :
    (program im pre).code.length = 7121 := by
  simp only [program,List.length_cons,List.length_append,List.length_drop,len,synth_length]

theorem program_at (len : im.code.length = 6958) (eng : Engine im) :
    CodeAt (program im pre) 0x1000 [entry] ∧ Schedule (program im pre) := by
  have body : (entry :: im.code.drop 1).length = 6958 := by
    rw [List.length_cons,List.length_drop,len]
  refine ⟨?_,schedule ?_ (engine_lift eng)⟩
  · apply CodeAt.of_append (pre:=[]) (post:=im.code.drop 1 ++ synthCode)
    · rfl
    · rfl
    · decide
  · apply CodeAt.of_append (pre:=entry :: im.code.drop 1) (post:=[])
    · simp only [program,List.append_nil,List.cons_append]
    · rw [body];rfl
    · rw [body,synth_length];decide

theorem jointRear : ∃ off, decodeInstruction rear = some (.base (.JAL .x0 off)) ∧
    0x1584#64+232#64+signExtend21 off = 0x13dc#64 :=
  ⟨2096496#21,rfl,rfl⟩

private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)

abbrev setupSteps := NttBoot.bootSteps + synthSteps + tapeCost
abbrev setupCycles := NttBoot.bootCycles + synthSteps + tapeCost

theorem startup {s : MachineState} (len : im.code.length = 6958) (eng : Engine im)
    (nc : CodeAt im 0x1584 (driver rear)) (lc : CodeAt im 0x17a4 tapeCode)
    (np : pre.length = 4896) (full : pre ++ FoldStream.dst = SigWindow.dst)
    (hp : s.pc = 0x1000) (hr : s.getReg .x2 = W 0xffec40)
    (empty : Cold s) (ld : DataAt SignerTape.diskData 0xffec40 s) :
    ∃ t steps cost, Steps (program im pre) s steps cost t ∧
      steps ≤ setupSteps ∧ cost ≤ setupCycles ∧
      t.pc = 0x13dc ∧ t.getReg .x2 = W 0xfe05f0 ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ (pre ++ FoldStream.dst ++ tables ++ fixedTail)) 0xfe05f0 t ∧
      MemEqOutside [(0xfe05f0,0x1000000)] s t := by
  obtain ⟨hf,h⟩ := program_at (pre:=pre) len eng
  have hc := code_at (pre:=pre) nc (by decide)
  have ha := code_at (pre:=pre) lc (by decide)
  let u := s.setPC 0x17a4
  have dec : decodeInstruction entry = some (.base (.JAL .x0 1956#21)) := rfl
  have su : Steps (program im pre) s 1 1 u :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp];rfl)
  obtain ⟨w,j,uw,hj,wp,wr,we,wd,wm⟩ := activate (s:=u) ha rfl hr empty ld
  obtain ⟨v,wv,vp,vr,vz,vd,vm⟩ := restore (s:=w) h wp wr we wd np full
  obtain ⟨x,i,c,vx,hi,hc',xp,xr,xd,xm⟩ :=
    install (s:=v) (a:=0xfe05f0) (suffix:=pre ++ FoldStream.dst ++ tables ++ fixedTail) hc jointRear vp vr (by decide)
      (by rw [List.length_append,List.length_append,List.length_append,np,FoldStream.dst_len,table_bytes,tail_len];decide) vz vd
  refine ⟨x,_,_,((su.trans uw).trans wv).trans vx,?_,?_,xp,xr,xd,?_⟩
  · unfold setupSteps synthSteps bootSteps;omega
  · unfold setupCycles synthSteps bootCycles;omega
  · intro q hq
    exact (xm q (by simp at hq ⊢;omega)).trans ((vm q hq).trans (wm q hq))

end ShrincsGolfCandidate.S2769.Machine.DpBoot

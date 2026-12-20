-- Modified 2026-12-19 (Yukon, K18 L3-L5: the keygen batch fallback calls the lazy walk's pieces (30-word block, keygen copies of its proofs, schedule -356 B); idea: RKursatV, submission 979dcf0d (change 18))
-- Modified 2026-12-19 (Yukon, K13R: one shared keygen left-entry load/reduce body; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, K6R: one shared keygen row-mark body; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-18 (Yukon, K6: the keygen book is unpacked straight to 0xfff690 from a stream above it, no book move; idea: kasimir47, submission 6439128f): the key generator is 1726 words; the stage leaves the book at 0xfff690 and the glue only builds the table.
-- Modified 2026-12-18 (Yukon, K5b: keygen schedule glue branches, ascent without x18 reloads or the defaults jump, order subroutine after the ascent; keygen schedule cuts: RKursatV, submission b9562a43): the driver is at 0x27f4, the unpacking stage at 0x2a14 (keygen schedule 6 words shorter); keygen 1733 words.
-- Modified 2026-12-18 (Yukon, K5a: keygen fold set-up from registers already set, keygen code from 0x15ac moves -8; keygen fold set-up: RKursatV, submission b9562a43): keygen code from 0x15ac moves -8.
-- Modified 2026-12-18 (Yukon, X8: keygen stage falls through into the glue, table body inline; keygen fall-through: iwantaname21, submission 733dc9e1): the entry word jumps to the unpacking stage at 0x2a34, which falls through into the generator at 0x2a90; keygen 1,741 words (the step and cycle bounds are kept).
-- Modified 2026-12-18 (Yukon, X5: one-byte-distance keygen stream and a 19-word unpacking loop; one-byte-distance keygen decoder: YBHM056, submission 4c9c375c): the key generator is 1744 words (the unpacking stage is 24).
-- Modified 2026-12-16. Relocate keygen startup after sharing the fallback sorter.
-- PiHiker, 2026-12-16. The key generator reconstructs its book and fold descriptors in place.
-- Key generation shares one pair of chain walks, layer 3 only.
-- Modified 2026-12-17 (Yukon): key generation replaced by RKursatV's PR 998 version (61aa268a); PR 998 already shares the sorter, so the sorter change above is superseded.
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Modified 2026-12-17 (Yukon, keygen v7): one keygen chain loop serves both chain kinds; bit 2 of x8 skips the absorbing words of each turn.
-- Modified 2026-12-17 (Yukon, keygen v6): the two keygen chain headers share one head; bit 2 of the call base x8 picks the plain or the absorbing loop.
-- Modified 2026-12-17 (Yukon, keygen v5): the keygen leaf runs its plain and absorbing pairs in one loop; calls go through x8 and the loops stop at an end pointer in x15.
-- Modified 2026-12-17 (Yukon, keygen v4): keygen chain calls run in three counted loops; x14, x15 and x9 walk the pairs, the passes and the roots.
-- Modified 2026-12-17 (Yukon, keygen v3): keygen chains call two shared headers with jal x4; x21, x24 and x17 carry from chain to chain.
-- Modified 2026-12-17 (Yukon, keygen d72): the keygen schedule calls the selector's sorter; its duplicate copy is gone.
-- Modified 2026-12-17 (Yukon, keygen v1h): keygen chains call two shared loop bodies with jal x4.
-- Modified 2026-12-16 by PiHiker. Link @prasincs PR 982 fold generation to the compressed NTT driver.
-- Modified 2026-12-16 (Yukon, packed data): the data segment is stored packed; the entry word jumps to an unpacking stage appended to the code, which rebuilds the old segment and continues at the generator.
import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.NttLink
import ShrincsGolfCandidate.Match.Machine.LzKg

namespace ShrincsGolfCandidate.S2769.Machine.KgLoad

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
open Survive.Fold91 (row91)
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def entry := 0x0110106f#32
def rear := 0xd05fe06f#32

/-- The driver's rear jump back to 0x13dc (Yukon K5a: the driver is at 0x25f0; keygen fold set-up: RKursatV, submission b9562a43). -/
theorem rear_jump : ∃ d, decodeInstruction rear = some (.base (.JAL .x0 d)) ∧
    W (4096+4*1404)+232#64+signExtend21 d = 0x13dc#64 :=
  ⟨2092292#21,rfl,rfl⟩

/-- Replace the entry word and preserve the PC of the NTT code.  The data segment is the
packed book `pre` and the raw descriptors (Yukon K6: the book is unpacked straight to 0xfff690); the unpacking stage
comes first and falls through into the generator (Yukon X8; keygen fall-through: iwantaname21, submission 733dc9e1). -/
def program (im : Image) (_pre : List Byte) : Image :=
  ⟨entry :: (im.code.drop 1 ++ driver rear ++ (LzKg.stage ++ FoldGen.kgGenCode)),LzKg.data⟩

variable {im : Image} {pre : List Byte}

theorem code_at {p : Word} {ws : List (BitVec 32)}
    (hc : CodeAt im p ws) (lo : 0x1004 ≤ p.toNat) : CodeAt (program im pre) p ws := by
  have h := packed_code (entry:=entry) (back:=rear) (suffix:=pre) hc lo
  obtain ⟨l,a,e,f⟩ := h
  refine ⟨l,a,e,?_⟩
  change ws <+: ((entry :: (im.code.drop 1 ++ driver rear)) ++ (LzKg.stage ++ FoldGen.kgGenCode)).drop _
  rw [List.drop_append]
  exact f.trans (List.prefix_append _ _)

theorem program_length (len : im.code.length = 1404) :
    (program im pre).code.length = 1597 := by
  simp only [program,List.length_cons,List.length_append,List.length_drop,
    len,driver_length,FoldGen.kgGenCode_length,LzKg.stage_length]

theorem program_at (len : im.code.length = 1404) :
    CodeAt (program im pre) 0x1000 [entry] ∧
    CodeAt (program im pre) 0x25f0 (driver rear) ∧ CodeAt (program im pre) 0x286c FoldGen.kgGenCode ∧
    CodeAt (program im pre) 0x2810 LzKg.stage := by
  have body : (entry :: im.code.drop 1).length = 1404 := by
    rw [List.length_cons,List.length_drop,len]
  refine ⟨?_,?_,?_,?_⟩
  · apply CodeAt.of_append (pre:=[])
      (post:=im.code.drop 1 ++ driver rear ++ (LzKg.stage ++ FoldGen.kgGenCode))
    · rfl
    · rfl
    · decide
  · apply CodeAt.of_append (pre:=entry :: im.code.drop 1) (post:=LzKg.stage ++ FoldGen.kgGenCode)
    · simp only [program,List.cons_append,List.append_assoc]
    · rw [body];rfl
    · rw [body,driver_length];decide
  · apply CodeAt.of_append (pre:=(entry :: im.code.drop 1) ++ driver rear ++ LzKg.stage)
      (post:=[])
    · simp only [program,List.append_nil,List.cons_append,List.append_assoc]
    · rw [List.length_append,List.length_append,body,driver_length,LzKg.stage_length];rfl
    · rw [List.length_append,List.length_append,body,driver_length,LzKg.stage_length,
        FoldGen.kgGenCode_length];decide
  · apply CodeAt.of_append (pre:=(entry :: im.code.drop 1) ++ driver rear) (post:=FoldGen.kgGenCode)
    · simp only [program,List.cons_append,List.append_assoc]
    · rw [List.length_append,body,driver_length];rfl
    · rw [List.length_append,body,driver_length,LzKg.stage_length];decide

private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)


abbrev steps := NttBoot.bootSteps + 5936 + LzKg.stageSteps
abbrev cycles := NttBoot.bootCycles + 8204 + LzKg.stageSteps

theorem startup {s : MachineState} (len : im.code.length = 1404)
    (np : pre.length = 864) (hp : s.pc = 0x1000) (hr0 : s.getReg .x2 = W 0xfffe80)
    (pad : s.getMem (W (0xfed310+74616)) = 0#64)
    (ld0 : DataAt LzKg.data 0xfffe80 s)
    (hz : ∀ a : Word, 0xfff690 ≤ a.toNat → (a.toNat < 0xfffe80 ∨ 0xfffff2 ≤ a.toNat) →
      s.getMem a = 0#64)
    (hm : Lz.bytesMatch (pre ++ (Lz.kgGap ++ FoldGen.kgDesc)) Lz.kgLzOut 0 = true) :
    ∃ t m y, Steps (program im pre) s m y t ∧ m ≤ steps ∧ y ≤ cycles ∧
      t.pc = 0x13dc ∧ t.getReg .x2 = W 0xfed310 ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ (pre ++ paddedFoldTable (row91 3))) 0xfed310 t ∧
      DataAt pre 0xfff690 t ∧ MemEqOutside [(0xfed310,0x1000000)] s t := by
  obtain ⟨hf,hc,h,hs⟩ := program_at (pre:=pre) len
  let u0 := s.setPC 0x2810
  have dec : decodeInstruction entry = some (.base (.JAL .x0 6160#21)) := rfl
  have su0 : Steps (program im pre) s 1 1 u0 :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp];rfl)
  obtain ⟨u,k,hk,uk,up,hr,hr11,ld,um⟩ :=
    LzKg.run hs (target:=pre ++ (Lz.kgGap ++ FoldGen.kgDesc))
      (by rw [List.length_append,List.length_append,np,Lz.kgGap_length,FoldGen.kgDesc_length]) hm u0 rfl
      (MachineState.getReg_setPC.trans hr0)
      (fun i hi => MachineState.getMem_setPC.trans (ld0 i hi))
      (fun a lo hi => MachineState.getMem_setPC.trans (hz a lo hi))
  have hk' : k ≤ 8454 := hk
  have su : Steps (program im pre) s (1+k) (1+k) u := su0.trans uk
  have um' (q : Word) (hq : q.toNat < 0xfff690 ∨ 0x1000000 ≤ q.toNat) : u.getMem q = s.getMem q :=
    (um q (by simp;omega)).trans MachineState.getMem_setPC
  have rest := FoldGen.dataAt_drop ld (by rw [np])
  rw [np] at rest
  have desc := FoldGen.dataAt_drop rest (by rw [Lz.kgGap_length])
  rw [Lz.kgGap_length] at desc
  obtain ⟨v,uv,vp,vr,tab,vm⟩ := FoldGen.kg_gen_run h u up hr hr11 desc
  have preV : DataAt pre 0xfff690 v := by
    intro i hi
    have cell := ld i (by rw [List.length_append];omega)
    rw [Machine.drop_take_left (by rw [np] at hi ⊢;omega)] at cell
    rw [np] at hi
    refine (vm _ (Or.inl ?_)).trans cell
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  have vd := joinData preV tab (by rw [np]) (by rw [np])
  have vz : v.getMem (W (0xfed310 + 74616)) = 0#64 :=
    (vm _ (Or.inl (by decide))).trans ((um' _ (Or.inl (by decide))).trans pad)
  obtain ⟨x,i,c,vx,hi,hy,xp,xr,xd,xm⟩ :=
    install (s:=v) (a:=0xfed310) (suffix:=pre ++ paddedFoldTable (row91 3)) hc rear_jump vp vr
      (by decide) (by rw [List.length_append,np,Keygen.table_size];decide) vz vd
  refine ⟨x,_,_,(su.trans uv).trans vx,?_,?_,xp,xr,xd,?_,?_⟩
  · unfold steps bootSteps LzKg.stageSteps;omega
  · unfold cycles bootCycles LzKg.stageSteps;omega
  · intro j hj
    refine (xm _ ?_).trans (preV j hj)
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro q hq
    have out : q.toNat < 0xfed310 ∨ 0x1000000 ≤ q.toNat := hq _ (List.mem_cons_self ..)
    exact (xm q (by simp;omega)).trans ((vm q (by omega)).trans (um' q (by omega)))

end ShrincsGolfCandidate.S2769.Machine.KgLoad

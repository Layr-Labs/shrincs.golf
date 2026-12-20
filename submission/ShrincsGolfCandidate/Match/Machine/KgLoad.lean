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

def entry := 0x51c0106f#32

/-- Replace the entry word and drop the NTT boot driver.  The data segment is the
packed book `pre` and the raw descriptors (Yukon K6: the book is unpacked straight to 0xfff690); the unpacking stage
comes first and falls through into the generator (Yukon X8; keygen fall-through: iwantaname21, submission 733dc9e1). -/
def program (im : Image) (_pre : List Byte) : Image :=
  ⟨entry :: (im.code.drop 1 ++ (LzKg.stage ++ FoldGen.kgGenCode)),LzKg.data⟩

variable {im : Image} {pre : List Byte}

theorem code_at {p : Word} {ws : List (BitVec 32)}
    (hc : CodeAt im p ws) (lo : 0x1004 ≤ p.toNat) : CodeAt (program im pre) p ws := by
  obtain ⟨l,a,e,f⟩ := hc
  refine ⟨l,a,e,?_⟩
  change ws <+: (entry :: (im.code.drop 1 ++ (LzKg.stage ++ FoldGen.kgGenCode))).drop ((p.toNat - 0x1000) / 4)
  cases hj : (p.toNat - 0x1000) / 4 with
  | zero => omega
  | succ k =>
    rw [List.drop_succ_cons, List.drop_append]
    rw [List.drop_drop, show 1 + k = k + 1 by omega]
    cases ws with
    | nil => exact List.nil_prefix
    | cons w ws' =>
      have hlen : k < (im.code.drop 1).length := by
        rw [hj] at f
        have hpos : 0 < (im.code.drop (k + 1)).length := by
          have := f.length_le; simp only [List.length_cons] at this; omega
        rw [List.length_drop] at hpos ⊢; omega
      have hsub : k - (im.code.drop 1).length = 0 := by omega
      rw [hsub, List.drop_zero]
      rw [hj] at f
      exact f.trans (List.prefix_append _ _)

theorem program_length (len : im.code.length = 1351) :
    (program im pre).code.length = 1408 := by
  simp only [program,List.length_cons,List.length_append,List.length_drop,
    len,FoldGen.kgGenCode_length,LzKg.stage_length]

theorem program_at (len : im.code.length = 1351) :
    CodeAt (program im pre) 0x1000 [entry] ∧
    CodeAt (program im pre) 0x251c LzKg.stage ∧
    CodeAt (program im pre) 0x2578 FoldGen.kgGenCode := by
  have body : (entry :: im.code.drop 1).length = 1351 := by
    rw [List.length_cons,List.length_drop,len]
  refine ⟨?_,?_,?_⟩
  · apply CodeAt.of_append (pre:=[])
      (post:=im.code.drop 1 ++ (LzKg.stage ++ FoldGen.kgGenCode))
    · rfl
    · rfl
    · decide
  · apply CodeAt.of_append (pre:=entry :: im.code.drop 1) (post:=FoldGen.kgGenCode)
    · simp only [program,List.cons_append,List.append_assoc]
    · rw [body];rfl
    · rw [body,LzKg.stage_length];decide
  · apply CodeAt.of_append (pre:=(entry :: im.code.drop 1) ++ LzKg.stage)
      (post:=[])
    · simp only [program,List.append_nil,List.cons_append,List.append_assoc]
    · rw [List.length_append,body,LzKg.stage_length];rfl
    · rw [List.length_append,body,LzKg.stage_length,FoldGen.kgGenCode_length];decide

private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)


abbrev steps := 5393 + LzKg.stageSteps
abbrev cycles := 7661 + LzKg.stageSteps

theorem startup {s : MachineState} (len : im.code.length = 1351)
    (np : pre.length = 864) (hp : s.pc = 0x1000) (hr0 : s.getReg .x2 = W 0xfffe80)
    (ld0 : DataAt LzKg.data 0xfffe80 s)
    (hz : ∀ a : Word, 0xfff690 ≤ a.toNat → (a.toNat < 0xfffe80 ∨ 0xfffff2 ≤ a.toNat) →
      s.getMem a = 0#64)
    (hm : Lz.bytesMatch (pre ++ (Lz.kgGap ++ FoldGen.kgDesc)) Lz.kgLzOut 0 = true) :
    ∃ t m y, Steps (program im pre) s m y t ∧ m ≤ steps ∧ y ≤ cycles ∧
      t.pc = 0x1004 ∧ t.getReg .x2 = W 0xfff690 ∧
      DataAt (pre ++ paddedFoldTable (row91 3)) 0xfff690 t ∧
      DataAt pre 0xfff690 t ∧ MemEqOutside [(0xfff690,0x1000000)] s t := by
  obtain ⟨hf,hs,h⟩ := program_at (pre:=pre) len
  let u0 := s.setPC 0x251c
  have dec : decodeInstruction entry = some (.base (.JAL .x0 5404#21)) := rfl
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
  refine ⟨v,_,_,su.trans uv,?_,?_,vp,vr,vd,preV,?_⟩
  · unfold steps LzKg.stageSteps;omega
  · unfold cycles LzKg.stageSteps;omega
  · intro q hq
    have out : q.toNat < 0xfff690 ∨ 0x1000000 ≤ q.toNat := hq _ (List.mem_cons_self ..)
    exact (vm q (by omega)).trans (um' q out)

end ShrincsGolfCandidate.S2769.Machine.KgLoad

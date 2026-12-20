-- Modified 2026-12-19 (Yukon, keygen+signer K1L): the keygen tail after the schedule moves by -324 (stage 0x2830, generator 0x2890, driver 0x2610; 1,412 tree words).
-- Modified 2026-12-19 (Yukon, keygen KD): the data segment is KD's token stream (232 bytes at 0xffff10); the 24-word stage at 0x2974 leaves the book at 0xfff690 and the 34-word glue follows at 0x29d4; keygen 1,687 code words.
-- Modified 2026-12-19 (Yukon, keygen K3): the keygen fallback's left entry load, `addi x4,x15,0` and full-width reduction (row loop 0x250c, bucket build 0x230c on the K2 image) become calls (`jal x1`) of one 23-word body `leftBodyK` after the row loop's `rowBodyK`, in keygen-only copies (`batchBuildCodeK`, `batchHeadUseCodeK`, `rowsCodeK`); the signer keeps the shared definitions; keygen 7,217 -> 7,145 bytes (-72).
-- Modified 2026-12-19 (Yukon, keygen K2): the keygen schedule's two `rowMarks` copies (0x2498, 0x2594) become calls (mode word + `jal x1`) of one body after the row loop's exit jump, in keygen-only copies of the row loop (section RowsLoopK); the signer's copy of the schedule keeps the shared definitions; keygen PCs from 0x25fc on move down by 88 bytes; keygen 7,305 -> 7,217 bytes (-88).
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43); RKursatV's keygen u18 cut from PR 1029 (b9562a43); RKursatV's keygen sch cut from PR 1029 (b9562a43); RKursatV's keygen ord cut from PR 1029 (b9562a43); RKursatV's keygen dfr cut from PR 1029 (b9562a43)): the keygen tree image is 1,533 words (fold set-up 21 words at 0x15a8, schedule tail 1,075 words), the NTT driver at 0x27f4; M7's 23-word stage at 0x2a14 and 41-word glue at 0x2a70 (were 0x2a34 and 0x2a90); keygen 1,733 code words. RKursatV's header lines of the five cuts follow M7's.
-- Modified 2026-12-18 (Yukon, short keygen decoder in the fall-through stage): YBHM056's 19-word one-byte-distance decoder and packed stream (PR 1024, 4c9c375c; shared limit setup after mdvillagra fb3613be) replace the 26-word loop of the stage at 0x2a34, which keeps its four setup words and still falls through into the glue, now at 0x2a90; keygen 7,337 bytes, total 45,001 bytes.
-- Modified 2026-12-18 (Yukon, keygen inline): the unpacking stage now sits at 0x2a34 and falls through into the glue; the glue runs the table generator body inline and resets sp itself (no jal/ret); keygen 7,365 bytes, total 47,901 bytes.
-- Modified 2026-12-18 (Yukon, keygen setup): the unpacking stage derives a1 and sp from a2 = 2^24; four setup words, keygen 7,377 bytes, total 47,913 bytes.
-- Modified 2026-12-18 (Yukon, keygen dfr): the keygen ascent sets the default prefix counts before its parent test, so its jump over them is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen fs): the keygen fold set-up builds x12 and x22 from x26 and x19 with one addi each; keygen PCs from 0x15ac on move down by 8 (-8 B).
-- Modified 2026-12-18 (Yukon, keygen ord): the keygen order subroutine moves after upCodeK, so arrangeCodeK's jump over it is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen u18): the keygen schedule's ascent (upCodeK) drops its two `lui x18,0x40`; x18 already holds the node table base there (-8 B).
-- Modified 2026-12-18 (Yukon, keygen sch): two branch-over-jump pairs of the keygen schedule glue become single branches (bgeu to upCodeK, beq to the root input) (-8 B).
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

-- Merge M8: the entry word is RKursatV's (PR 1029): `j 0x2a14`, the stage; the driver's
-- return word `rear` is his as well (the driver is at 0x26b0).
def entry := 0x0310106f#32
def rear := 0xce5fe06f#32

/-- Replace the entry word and preserve the PC of the NTT code.  The data segment is the
token stream of the book `pre` (Yukon KD); the stage precedes the generator. -/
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

theorem program_length (len : im.code.length = 1412) :
    (program im pre).code.length = 1606 := by
  simp only [program,List.length_cons,List.length_append,List.length_drop,
    len,driver_length,FoldGen.kgGenCode_length,LzKg.stage_length]

theorem program_at (len : im.code.length = 1412) :
    CodeAt (program im pre) 0x1000 [entry] ∧
    CodeAt (program im pre) 0x2610 (driver rear) ∧ CodeAt (program im pre) 0x2890 FoldGen.kgGenCode ∧
    CodeAt (program im pre) 0x2830 LzKg.stage := by
  have body : (entry :: im.code.drop 1).length = 1412 := by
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


abbrev steps := NttBoot.bootSteps + 5393 + LzKg.stageSteps
abbrev cycles := NttBoot.bootCycles + 7661 + LzKg.stageCycles

theorem startup {s : MachineState} (len : im.code.length = 1412)
    (np : pre.length = 864) (hp : s.pc = 0x1000) (hr0 : s.getReg .x2 = W 0xffff10)
    (pad : s.getMem (W (0xfed310+74616)) = 0#64)
    (ld0 : DataAt LzKg.data 0xffff10 s)
    (hz : ∀ a : Word, 0xfff690 ≤ a.toNat → (a.toNat < 0xffff10 ∨ 0xfffff8 ≤ a.toNat) →
      s.getMem a = 0#64)
    (hm : LzKg.kdOk pre FoldGen.kgDesc = true) :
    ∃ t m y, Steps (program im pre) s m y t ∧ m ≤ steps ∧ y ≤ cycles ∧
      t.pc = 0x13dc ∧ t.getReg .x2 = W 0xfed310 ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ (pre ++ paddedFoldTable (row91 3))) 0xfed310 t ∧
      DataAt pre 0xfff690 t ∧ MemEqOutside [(0xfed310,0x1000000)] s t := by
  obtain ⟨hf,hc,h,hs⟩ := program_at (pre:=pre) len
  let u0 := s.setPC 0x2830
  have dec : decodeInstruction entry = some (.base (.JAL .x0 6192#21)) := rfl
  have su0 : Steps (program im pre) s 1 1 u0 :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp];rfl)
  obtain ⟨u,uk,up,hr,h10,book,desc,um⟩ :=
    LzKg.run hs hm FoldGen.kgDesc_length u0 rfl
      (MachineState.getReg_setPC.trans hr0)
      (fun i hi => MachineState.getMem_setPC.trans (ld0 i hi))
      (fun a lo hi => MachineState.getMem_setPC.trans (hz a lo hi))
  have su := su0.trans uk
  have um' (q : Word) (hq : q.toNat < 0xfff690 ∨ 0x1000000 ≤ q.toNat) : u.getMem q = s.getMem q :=
    (um q (by simp;omega)).trans MachineState.getMem_setPC
  obtain ⟨v,uv,vp,vr,tab,vm⟩ := FoldGen.kg_gen_run h u up hr h10 desc
  have preV : DataAt pre 0xfff690 v := by
    intro i hi
    rw [np] at hi
    exact (vm _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (book i (by omega))
  have vd := joinData preV tab (by rw [np]) (by rw [np])
  have vz : v.getMem (W (0xfed310 + 74616)) = 0#64 :=
    (vm _ (Or.inl (by decide))).trans ((um' _ (Or.inl (by decide))).trans pad)
  obtain ⟨x,i,c,vx,hi,hy,xp,xr,xd,xm⟩ :=
    install (s:=v) (a:=0xfed310) (suffix:=pre ++ paddedFoldTable (row91 3)) hc kg_jumps.rear vp vr
      (by decide) (by rw [List.length_append,np,Keygen.table_size];decide) vz vd
  refine ⟨x,_,_,(su.trans uv).trans vx,?_,?_,xp,xr,xd,?_,?_⟩
  · unfold steps bootSteps LzKg.stageSteps;omega
  · unfold cycles bootCycles LzKg.stageCycles;omega
  · intro j hj
    refine (xm _ ?_).trans (preV j hj)
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro q hq
    have out : q.toNat < 0xfed310 ∨ 0x1000000 ≤ q.toNat := hq _ (List.mem_cons_self ..)
    exact (xm q (by simp;omega)).trans ((vm q (by omega)).trans (um' q (by omega)))

end ShrincsGolfCandidate.S2769.Machine.KgLoad

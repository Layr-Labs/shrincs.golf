-- Modified 2026-12-16 by PiHiker. Link @prasincs PR 982 fold generation to the compressed NTT driver.
import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.NttLink

namespace ShrincsGolfCandidate.S2769.Machine.KgLoad

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
open Survive.Fold91 (row91)
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def entry := 0x5580206f#32
def rear := 0xfbdfd06f#32

/-- Replace the entry word and preserve the PC of the NTT code. -/
def program (im : Image) (_pre : List Byte) : Image :=
  ⟨entry :: (im.code.drop 1 ++ driver rear ++ FoldGen.kgGenCode), Lz0Data.kgBytes ++ FoldGen.kgDesc⟩

variable {im : Image} {pre : List Byte}

theorem code_at {p : Word} {ws : List (BitVec 32)}
    (hc : CodeAt im p ws) (lo : 0x1004 ≤ p.toNat) : CodeAt (program im pre) p ws := by
  have h := packed_code (entry:=entry) (back:=rear) (suffix:=Lz0Data.kgBytes) hc lo
  obtain ⟨l,a,e,f⟩ := h
  refine ⟨l,a,e,?_⟩
  change ws <+: ((entry :: (im.code.drop 1 ++ driver rear)) ++ FoldGen.kgGenCode).drop _
  rw [List.drop_append]
  exact f.trans (List.prefix_append _ _)

theorem program_length (len : im.code.length = 2254) :
    (program im pre).code.length = 2465 := by
  simp only [program,List.length_cons,List.length_append,List.length_drop,
    len,driver_length,FoldGen.kgGenCode_length]

theorem program_at (len : im.code.length = 2254) :
    CodeAt (program im pre) 0x1000 [entry] ∧
    CodeAt (program im pre) 0x3338 (driver rear) ∧ CodeAt (program im pre) 0x3558 FoldGen.kgGenCode := by
  have body : (entry :: im.code.drop 1).length = 2254 := by
    rw [List.length_cons,List.length_drop,len]
  refine ⟨?_,?_,?_⟩
  · apply CodeAt.of_append (pre:=[]) (post:=im.code.drop 1 ++ driver rear ++ FoldGen.kgGenCode)
    · rfl
    · rfl
    · decide
  · apply CodeAt.of_append (pre:=entry :: im.code.drop 1) (post:=FoldGen.kgGenCode)
    · simp only [program,List.cons_append,List.append_assoc]
    · rw [body];rfl
    · rw [body,driver_length];decide
  · apply CodeAt.of_append (pre:=(entry :: im.code.drop 1) ++ driver rear) (post:=[])
    · simp only [program,List.append_nil,List.cons_append]
    · rw [List.length_append,body,driver_length];rfl
    · rw [List.length_append,body,driver_length,FoldGen.kgGenCode_length];decide

private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)


abbrev steps := NttBoot.bootSteps + 11637
abbrev cycles := NttBoot.bootCycles + 13905

theorem startup {s : MachineState} (len : im.code.length = 2254)
    (hpre : pre = Lz0.evalOps [] Lz0Data.kgOps) (hp : s.pc = 0x1000) (hr : s.getReg .x2 = W 0xfffe90)
    (pad : s.getMem (W (0xfed310+74616)) = 0#64)
    (ld : DataAt (Lz0Data.kgBytes ++ FoldGen.kgDesc) 0xfffe90 s) :
    ∃ t m y, Steps (program im pre) s m y t ∧ m ≤ steps ∧ y ≤ cycles ∧
      t.pc = 0x13dc ∧ t.getReg .x2 = W 0xfed310 ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ (pre ++ paddedFoldTable (row91 3))) 0xfed310 t ∧
      DataAt pre 0xfff690 t ∧ MemEqOutside [(0xfed310,0x1000000)] s t := by
  obtain ⟨hf,hc,h⟩ := program_at (pre:=pre) len
  let u := s.setPC 0x3558
  have dec : decodeInstruction entry = some (.base (.JAL .x0 9560#21)) := rfl
  have su : Steps (program im pre) s 1 1 u :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp];rfl)
  have hK : DataAt Lz0Data.kgBytes 0xfffe90 u := fun i hi => by
    have cell := ld i (by rw [List.length_append]; omega)
    rw [Machine.drop_take_left (by rw [Lz0Data.kgBytes_len] at hi ⊢; omega)] at cell
    exact cell
  have desc := FoldGen.dataAt_drop ld (by rw [Lz0Data.kgBytes_len])
  rw [Lz0Data.kgBytes_len] at desc
  obtain ⟨v,uv,vp,vr,preV0,tab,vm⟩ := FoldGen.kg_gen_run h u rfl hr hK desc
  have preV : DataAt pre 0xfff690 v := hpre ▸ preV0
  have np : pre.length = 864 := by rw [hpre, Lz0Data.kg_meta.2.2.2.1]
  have vd := joinData preV tab (by rw [np]) (by rw [np])
  have vz : v.getMem (W (0xfed310 + 74616)) = 0#64 := (vm _ (Or.inl (by decide))).trans pad
  have htab_len : (paddedFoldTable (row91 3)).length = 1552 := by
    rw [← FoldGen.tabWords_odd3, FoldGen.wordsLE_length', FoldGen.pairWords_length,
      FoldGen.tabCells_length _ _ _ (by decide)]; rfl
  obtain ⟨x,i,c,vx,hi,hy,xp,xr,xd,xm⟩ :=
    install (s:=v) (a:=0xfed310) (suffix:=pre ++ paddedFoldTable (row91 3)) hc kg_jumps.rear vp vr
      (by decide) (by rw [List.length_append,np,htab_len];decide) vz vd
  refine ⟨x,_,_,(su.trans uv).trans vx,?_,?_,xp,xr,xd,?_,?_⟩
  · unfold steps bootSteps;omega
  · unfold cycles bootCycles;omega
  · intro j hj
    refine (xm _ ?_).trans (preV j hj)
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro q hq
    have out : q.toNat < 0xfed310 ∨ 0x1000000 ≤ q.toNat := hq _ (List.mem_cons_self ..)
    exact (xm q (by simp;omega)).trans (vm q (by omega))

end ShrincsGolfCandidate.S2769.Machine.KgLoad

-- Modified 2026-12-16. Relocate keygen startup after sharing the fallback sorter.
-- PiHiker, 2026-12-16. The key generator reconstructs its book and fold descriptors in place.
-- Key generation shares one pair of chain walks, layer 3 only.
-- Modified 2026-12-16 by PiHiker. Link @prasincs PR 982 fold generation to the compressed NTT driver.
import ShrincsGolfCandidate.Match.Machine.KgTape

namespace ShrincsGolfCandidate.S2769.Machine.KgLoad

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
open Survive.Fold91 (row91)
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def entry := 0x5390106f#32
def rear := 0x889fe06f#32

/-- Replace the entry word and preserve the PC of the NTT code. -/
def program (im : Image) (_pre : List Byte) : Image :=
  ⟨entry :: (im.code.drop 1 ++ driver rear ++ (FoldGen.kgGenCode ++ KgTape.code)),KgTape.disk⟩

variable {im : Image} {pre : List Byte}

theorem code_at {p : Word} {ws : List (BitVec 32)}
    (hc : CodeAt im p ws) (lo : 0x1004 ≤ p.toNat) : CodeAt (program im pre) p ws := by
  have h := packed_code (entry:=entry) (back:=rear) (suffix:=pre) hc lo
  obtain ⟨l,a,e,f⟩ := h
  refine ⟨l,a,e,?_⟩
  change ws <+: ((entry :: (im.code.drop 1 ++ driver rear)) ++ (FoldGen.kgGenCode ++ KgTape.code)).drop _
  rw [List.drop_append]
  exact f.trans (List.prefix_append _ _)

theorem program_length (len : im.code.length = 1691) :
    (program im pre).code.length = 1901 := by
  simp only [program,List.length_cons,List.length_append,List.length_drop,
    len,driver_length,FoldGen.kgGenCode_length,KgTape.code_len]

theorem program_at (len : im.code.length = 1691) :
    CodeAt (program im pre) 0x1000 [entry] ∧
    CodeAt (program im pre) 0x2a6c (driver rear) ∧ CodeAt (program im pre) 0x2c8c FoldGen.kgGenCode ∧
    CodeAt (program im pre) 0x2d38 KgTape.code := by
  have body : (entry :: im.code.drop 1).length = 1691 := by
    rw [List.length_cons,List.length_drop,len]
  refine ⟨?_,?_,?_,?_⟩
  · apply CodeAt.of_append (pre:=[]) (post:=im.code.drop 1 ++ driver rear ++ (FoldGen.kgGenCode ++ KgTape.code))
    · rfl
    · rfl
    · decide
  · apply CodeAt.of_append (pre:=entry :: im.code.drop 1) (post:=FoldGen.kgGenCode ++ KgTape.code)
    · simp only [program,List.cons_append,List.append_assoc]
    · rw [body];rfl
    · rw [body,driver_length];decide
  · apply CodeAt.of_append (pre:=(entry :: im.code.drop 1) ++ driver rear) (post:=KgTape.code)
    · simp only [program,List.cons_append,List.append_assoc]
    · rw [List.length_append,body,driver_length];rfl
    · rw [List.length_append,body,driver_length,FoldGen.kgGenCode_length];decide
  · apply CodeAt.of_append (pre:=(entry :: im.code.drop 1) ++ driver rear ++ FoldGen.kgGenCode) (post:=[])
    · simp only [program,List.append_nil,List.cons_append,List.append_assoc]
    · rw [List.length_append,List.length_append,body,driver_length,FoldGen.kgGenCode_length];rfl
    · rw [List.length_append,List.length_append,body,driver_length,FoldGen.kgGenCode_length,KgTape.code_len];decide

private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)


abbrev steps := NttBoot.bootSteps + 5936 + KgTape.budget
abbrev cycles := NttBoot.bootCycles + 8204 + KgTape.budget

theorem startup {s : MachineState} (len : im.code.length = 1691)
    (np : pre.length = 864) (hp : s.pc = 0x1000) (hr : s.getReg .x2 = W 0xfffe80)
    (hm : Lz.bytesMatch (pre ++ FoldGen.kgDesc) KgTape.expanded 0 = true) (cold : KgTape.Cold s)
    (pad : s.getMem (W (0xfed310+74616)) = 0#64)
    (static : DataAt KgTape.disk 0xfffe80 s) :
    ∃ t m y, Steps (program im pre) s m y t ∧ m ≤ steps ∧ y ≤ cycles ∧
      t.pc = 0x13dc ∧ t.getReg .x2 = W 0xfed310 ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ (pre ++ paddedFoldTable (row91 3))) 0xfed310 t ∧
      DataAt pre 0xfff690 t ∧ MemEqOutside [(0xfed310,0x1000000)] s t := by
  obtain ⟨hf,hc,h,ha⟩ := program_at (pre:=pre) len
  let u := s.setPC 0x2d38
  have dec : decodeInstruction entry = some (.base (.JAL .x0 7480#21)) := rfl
  have su : Steps (program im pre) s 1 1 u :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp];rfl)
  obtain ⟨w,j,uw,hj,wp,wr,ld,wm⟩ := KgTape.activate (s:=u) ha rfl np hm hr cold static
  have desc := FoldGen.dataAt_drop ld (by rw [np])
  rw [np] at desc
  obtain ⟨v,wv,vp,vr,read,tab,vm⟩ := FoldGen.kg_gen_run h w wp wr desc
  have preV : DataAt pre 0xfff690 v := by
    intro i hi
    have cell := ld i (by rw [List.length_append];omega)
    rw [Machine.drop_take_left (by rw [np] at hi ⊢;omega)] at cell
    exact (read i (by omega)).trans cell
  have vd := joinData preV tab (by rw [np]) (by rw [np])
  have vz : v.getMem (W (0xfed310 + 74616)) = 0#64 := (vm _ (Or.inl (by decide))).trans
    ((wm _ (by simp [W])).trans pad)
  obtain ⟨x,i,c,vx,hi,hy,xp,xr,xd,xm⟩ :=
    install (s:=v) (a:=0xfed310) (suffix:=pre ++ paddedFoldTable (row91 3)) hc kg_jumps.rear vp vr
      (by decide) (by rw [List.length_append,np,Keygen.table_size];decide) vz vd
  refine ⟨x,_,_,((su.trans uw).trans wv).trans vx,?_,?_,xp,xr,xd,?_,?_⟩
  · unfold steps bootSteps;omega
  · unfold cycles bootCycles;omega
  · intro j hj
    refine (xm _ ?_).trans (preV j hj)
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro q hq
    have out : q.toNat < 0xfed310 ∨ 0x1000000 ≤ q.toNat := hq _ (List.mem_cons_self ..)
    exact (xm q (by simp;omega)).trans ((vm q (by omega)).trans (wm q (by simp;omega)))

end ShrincsGolfCandidate.S2769.Machine.KgLoad

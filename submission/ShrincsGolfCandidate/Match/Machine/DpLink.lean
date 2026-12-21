import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.DpInstall
import ShrincsGolfCandidate.Match.Machine.LzSgTab
import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.MulAddCode
local notation "F7"=>RiscvZkvm.Rv64.MachineState
local notation "HJ"=>ShrincsGolfCandidate.M167_2832.Machine.Rv.CodeAt
local notation "HM"=>ShrincsGolfCandidate.S2795.Machine.Base.bv_ofNat_toNat_of_lt
local notation "JG"=>ShrincsGolf.MEMORY_BYTES
local notation "JW"=>RiscvZkvm.Rv64.MachineState.getReg_setPC
namespace ShrincsGolfCandidate.S2769.Machine.FoldGen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt paddedFoldTable bytesLE wordsLE)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
theorem sg_fold_bytes :
  Lz.natBytes 3504 Lz.sgFoldNat=paddedFoldTable (row91 1) ++ paddedFoldTable (row91 0):=by
 decide +kernel
theorem zO : ∀ i < 9,
  (extractHalfword (bytesToWordLE ((LzSg.data.drop (8*(i / 4))).take 8)) (i % 4)).toNat =
   descOdd.getD i 0:=by
 decide +kernel
theorem zG : ∀ i < 9,
  (extractHalfword (bytesToWordLE ((LzSg.data.drop (8*((9+i) / 4))).take 8)) ((9+i) % 4)).toNat =
   descEven.getD i 0:=by
 decide +kernel
abbrev zS : List (BitVec 32):=(DpBoot.glueCode.drop 0).take 6
abbrev zX : List (BitVec 32):=(DpBoot.glueCode.drop 7).take 2
shrincs_block sgG1Block:=symRun {} zS 0x52a0#64 6
shrincs_block sgG2Block:=symRun {} zX 0x52bc#64 2
private theorem yS {im : Image} {s : F7} {p : Word} {d : BitVec 21}
  (hf : fetch im s=some (.base (.JAL .x0 d))) (hp : s.pc+signExtend21 d=p) :
  Steps im s 1 1 (s.setPC p):=by
 have hs : ordinaryStep s (.base (.JAL .x0 d))=some (s.setPC p):=by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
 exact Steps.step hf hs (Steps.refl _)
theorem sg_fold_run {im : Image} (hg : HJ im 0x52a0#64 DpBoot.glueCode)
    (hT : HJ im 0x24e0#64 tabCode)
    (s : F7) (hpc : s.pc=0x52a0#64) (hx2 : s.getReg .x2=W 0xfff9f0)
    (hD : DataAt LzSg.data 0xfff9f0 s)
    (hz : ∀ k : Word,0xff3c90≤k.toNat→k.toNat < 0xff4a40→s.getMem k=0#64) :
    ∃ t,Steps im s 12169 17299 t∧t.pc=0x5368#64∧t.getReg .x2=W 0xfffa14 ∧
      DataAt (paddedFoldTable (row91 1) ++ paddedFoldTable (row91 0)) 0xff3c90 t ∧
      (∀ k : Word,(k.toNat < 0xff3c90∨0xff4a40≤k.toNat)→t.getMem k=s.getMem k):=by
  have hmem : JG=2 ^ 24:=rfl
  have hlen : LzSg.data.length=1552:=LzSg.data_length
  have lenO : (tabCells 7 43 descOdd).length=388:=by rw [tabCells_length _ _ _ (by decide)];rfl
  have lenE : (tabCells 6 54 descEven).length=487:=by rw [tabCells_length _ _ _ (by decide)];rfl
  have hc1 : HJ im 0x52a0#64 zS:=CodeAt.sub hg 0 6 (by decide)
  have st1:=symRun_sound sgG1Block hc1 s hpc (by simp only [sgG1Block.res,Result.obligs,Oblig.all])
  let u1:=sgG1Block.res.toState s
  have hu1_pc : u1.pc=0x52b8#64:=rfl
  have hu1_mem : ∀ a,u1.getMem a=s.getMem a:=SymState.memEq_of_nil (st:=sgG1Block.res.st) rfl s _
  have hu1_2 : u1.getReg .x2=W 0xfff9f0:=hx2
  have hu1_10 : u1.getReg .x10=W 0xff3c90:=rfl
  have hu1_12 : u1.getReg .x12=W 42:=rfl
  have hu1_13 : u1.getReg .x13=W 7:=rfl
  have hu1_30 : u1.getReg .x30=W 32768:=rfl
  have hu1_31 : u1.getReg .x31=W 72:=rfl
  have hf1 : fetch im u1=some (.base (.JAL .x1 2085416#21)):=by
    rw [CodeAt.fetch_at hg 6 0xa28fd0ef#32 rfl u1 (by rw [hu1_pc];rfl)];rfl
  have hj1:=BootNtt.Steps.of_jal_reg hf1
  let u2:=(u1.setReg .x1 (u1.pc+4#64)).setPC (u1.pc+signExtend21 2085416#21)
  have hu2_pc : u2.pc=0x24e0#64:=by show u1.pc+signExtend21 2085416#21=_;rw [hu1_pc];rfl
  have hu2_reg : ∀ x,x ≠ .x1→u2.getReg x=u1.getReg x:=fun x hx => by
    simp only [u2,JW];exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu2_ra : u2.getReg .x1=0x52bc#64:=by
    simp only [u2,JW];rw [MachineState.getReg_setReg_eq (by decide),hu1_pc];rfl
  have hu2_mem : ∀ a,u2.getMem a=s.getMem a:=fun a => hu1_mem a
  have hdescO : ∀ i < 9,(u2.getHalfword (W (0xfff9f0+2*i))).toNat=descOdd.getD i 0:=by
    intro i hi
    have e0 : u2.getHalfword (W (0xfff9f0+2*i))=s.getHalfword (W (0xfff9f0+2*i)):=by
      unfold MachineState.getHalfword;rw [hu2_mem]
    rw [e0,half_of_dataAt hD (by decide) (by rw [hlen];decide) i (by rw [hlen];omega),zO i hi]
  obtain ⟨u3,hr3,hu3_pc,hw3,hu3_10,hu3_2,hu3_pres⟩ :=
    tab_run hT (m:=7) (w:=43) (base:=0xff3c90) (dp:=0xfff9f0) (ds:=descOdd) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u2 hu2_pc
      ((hu2_reg .x2 (by decide)).trans hu1_2) ((hu2_reg .x10 (by decide)).trans hu1_10)
      ((hu2_reg .x12 (by decide)).trans hu1_12) ((hu2_reg .x13 (by decide)).trans hu1_13)
      ((hu2_reg .x30 (by decide)).trans hu1_30) ((hu2_reg .x31 (by decide)).trans hu1_31) hdescO
  have hu3_pc' : u3.pc=0x52bc#64:=by rw [hu3_pc,hu2_ra];rfl
  have hc2 : HJ im 0x52bc#64 zX:=CodeAt.sub hg 7 2 (by decide)
  have st2:=symRun_sound sgG2Block hc2 u3 hu3_pc' (by simp only [sgG2Block.res,Result.obligs,Oblig.all])
  let u4:=sgG2Block.res.toState u3
  have hu4_pc : u4.pc=0x52c4#64:=rfl
  have hu4_mem : ∀ a,u4.getMem a=u3.getMem a:=SymState.memEq_of_nil (st:=sgG2Block.res.st) rfl u3 _
  have hu4_2 : u4.getReg .x2=W 0xfffa02:=hu3_2
  have hu4_10 : u4.getReg .x10=W 0xff42a0:=hu3_10
  have hu4_12 : u4.getReg .x12=W 53:=rfl
  have hu4_13 : u4.getReg .x13=W 6:=rfl
  have hu4_30 : u4.getReg .x30=W 32768 :=
    (hu3_pres .x30 (by decide)).trans ((hu2_reg .x30 (by decide)).trans hu1_30)
  have hu4_31 : u4.getReg .x31=W 72 :=
    (hu3_pres .x31 (by decide)).trans ((hu2_reg .x31 (by decide)).trans hu1_31)
  have hf2 : fetch im u4=some (.base (.JAL .x1 2085404#21)):=by
    rw [CodeAt.fetch_at hg 9 0xa1cfd0ef#32 rfl u4 (by rw [hu4_pc];rfl)];rfl
  have hj2:=BootNtt.Steps.of_jal_reg hf2
  let u5:=(u4.setReg .x1 (u4.pc+4#64)).setPC (u4.pc+signExtend21 2085404#21)
  have hu5_pc : u5.pc=0x24e0#64:=by show u4.pc+signExtend21 2085404#21=_;rw [hu4_pc];rfl
  have hu5_reg : ∀ x,x ≠ .x1→u5.getReg x=u4.getReg x:=fun x hx => by
    simp only [u5,JW];exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu5_ra : u5.getReg .x1=0x52c8#64:=by
    simp only [u5,JW];rw [MachineState.getReg_setReg_eq (by decide),hu4_pc];rfl
  have hu5_mem : ∀ a,u5.getMem a=u3.getMem a:=fun a => hu4_mem a
  have hdescE : ∀ i < 9,(u5.getHalfword (W (0xfffa02+2*i))).toNat=descEven.getD i 0:=by
    intro i hi
    have e0 : u5.getHalfword (W (0xfffa02+2*i))=s.getHalfword (W (0xfff9f0+2*(9+i))):=by
      rw [show 0xfffa02+2*i=0xfff9f0+2*(9+i) by omega]
      have e1 : u5.getHalfword (W (0xfff9f0+2*(9+i)))=u3.getHalfword (W (0xfff9f0+2*(9+i))):=by
        unfold MachineState.getHalfword;rw [hu5_mem]
      rw [e1,hw3.half (by omega) (by omega) (Or.inr (by rw [lenO] <;> omega))]
      unfold MachineState.getHalfword;rw [hu2_mem]
    rw [e0,half_of_dataAt hD (by decide) (by rw [hlen];decide) (9+i) (by rw [hlen];omega),zG i hi]
  obtain ⟨u6,hr6,hu6_pc,hw6,-,hu6_2,-⟩ :=
    tab_run hT (m:=6) (w:=54) (base:=0xff42a0) (dp:=0xfffa02) (ds:=descEven) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u5 hu5_pc
      ((hu5_reg .x2 (by decide)).trans hu4_2) ((hu5_reg .x10 (by decide)).trans hu4_10)
      ((hu5_reg .x12 (by decide)).trans hu4_12) ((hu5_reg .x13 (by decide)).trans hu4_13)
      ((hu5_reg .x30 (by decide)).trans hu4_30) ((hu5_reg .x31 (by decide)).trans hu4_31) hdescE
  have hu6_pc' : u6.pc=0x52c8#64:=by rw [hu6_pc,hu5_ra];rfl
  have hf3 : fetch im u6=some (.base (.JAL .x0 160#21)):=by
    rw [CodeAt.fetch_at hg 10 0x0a00006f#32 rfl u6 (by rw [hu6_pc'];rfl)];rfl
  have hj3 : Steps im u6 1 1 (u6.setPC 0x5368#64):=yS hf3 (by rw [hu6_pc'];rfl)
  have hm6 : ∀ k,(u6.setPC 0x5368#64).getMem k=u6.getMem k:=fun _ => MachineState.getMem_setPC
  have cellsO : ∀ g < (tabCells 7 43 descOdd).length,
      w32 (u6.setPC 0x5368#64) (0xff3c90+4*g)=(tabCells 7 43 descOdd).getD g 0:=by
    intro g hg
    rw [lenO] at hg
    rw [w32_congr hm6,hw6.out (0xff3c90+4*g) (by omega) (by omega) (Or.inl (by omega)),
      w32_congr hu5_mem,hw3.cells g (by rw [lenO];exact hg)]
  have cellsE : ∀ g < (tabCells 6 54 descEven ++ [0]).length,
      w32 (u6.setPC 0x5368#64) (0xff42a0+4*g)=(tabCells 6 54 descEven ++ [0]).getD g 0:=by
    intro g hg
    rw [List.length_append,lenE] at hg
    rw [w32_congr hm6,List.getD_eq_getElem?_getD]
    by_cases hg' : g < 487
    · rw [List.getElem?_append_left (by rw [lenE];exact hg'),← List.getD_eq_getElem?_getD]
      exact hw6.cells g (by rw [lenE];exact hg')
    · have h7 : g=487:=by simp at hg;omega
      subst h7
      rw [List.getElem?_append_right (by rw [lenE] <;> omega),lenE]
      simp only [Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
      rw [hw6.out (0xff42a0+4*487) (by omega) (by omega) (Or.inr (by rw [lenE] <;> omega)),
        w32_congr hu5_mem,
        hw3.out (0xff42a0+4*487) (by omega) (by omega) (Or.inr (by rw [lenO] <;> omega)),
        w32_congr hu2_mem,w32_def s (by omega) (by omega),
        hz (W (0xff42a0+4*487 - (0xff42a0+4*487) % 8)) (by decide) (by decide)]
      all_goals rfl
  have dO : DataAt (paddedFoldTable (row91 1)) 0xff3c90 (u6.setPC 0x5368#64):=by
    rw [← tabWords_odd1]
    exact dataAt_of_cells cellsO (by decide) (by rw [lenO];decide)
  have dE : DataAt (paddedFoldTable (row91 0)) 0xff42a0 (u6.setPC 0x5368#64):=by
    rw [← tabWords_even]
    exact dataAt_of_cells cellsE (by decide) (by rw [List.length_append,lenE];decide)
  have lpO : (paddedFoldTable (row91 1)).length=1552:=by
    rw [← tabWords_odd1,wordsLE_length',pairWords_length,lenO] <;> rfl
  refine ⟨u6.setPC 0x5368#64,Steps.of_eq ((((((st1.trans hj1).trans hr3).trans st2).trans hj2).trans hr6).trans hj3)
    (by decide) (by decide),rfl,MachineState.getReg_setPC.trans hu6_2,
    NttBoot.joinData dO dE (by rw [lpO]) (by rw [lpO]), ?_⟩
  intro k hk
  rw [hm6,hw6.keys k (by rw [lenE];omega),hu5_mem,hw3.keys k (by rw [lenO];omega),hu2_mem]
end ShrincsGolfCandidate.S2769.Machine.FoldGen
namespace ShrincsGolfCandidate.S2769.Machine.DpBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
-- The word at offset 1088 is 6. Store the last word there until startup.
-- Offsets 1088 and 1864 are both aligned, and fit signed 12-bit immediates.
def entry:=0x7f10106f#32
def restoreCode : List (BitVec 32) :=
 [0x44013283#32,0x74513423#32,0x00600293#32,
  0x44513023#32,0x00000293#32,0x8acff06f#32]
def diskFront := Lz.natBytes 1088 Lz.sgNatAll
def diskMid := Lz.natBytes 768 (Lz.sgNatAll >>> (8*1096))
def diskTail := Lz.natBytes 8 (Lz.sgNatAll >>> (8*1864))
def diskData := diskFront ++ (diskTail ++ diskMid)
theorem disk_length : diskData.length=1864:=by
 rw [diskData,List.length_append,List.length_append,diskFront,diskTail,diskMid,
   Lz.natBytes_length,Lz.natBytes_length,Lz.natBytes_length]
theorem disk_decode :
 LzSg.dataC ++ LzSg.data =
 diskFront ++ (Lz.natBytes 8 6 ++ (diskMid ++ diskTail)):=by
 rw [← LzSg.dataAll_eq]
 decide +kernel
def rear:=0xcf1ff06f#32
def embedded:=synthCode ++ LzSg.stage
theorem embedded_length : embedded.length=173:=by
 rw [embedded,List.length_append,synth_length,LzSg.stage_length]
def put {α : Type} (l : List α) (i : Nat) (vs : List α) : List α := l.take i ++ (vs ++ l.drop (i+vs.length))
theorem put_get {α : Type} {l vs : List α} {i k : Nat} (hd : k < i∨i+vs.length≤k) (hk : k < l.length) :
   (put l i vs)[k]? = l[k]? := by
 unfold put
 rcases hd with hd | hd
 · rw [List.getElem?_append_left (by simp <;> omega)]
   simp [hd]
 · rw [List.getElem?_append_right (by simp <;> omega),List.getElem?_append_right (by simp <;> omega)]
   simp [List.getElem?_drop]
   congr 1;omega
theorem qf {α : Type} {l ws vs : List α} {i j : Nat} (h : ws <+: l.drop j)
    (hd : j+ws.length≤ i∨i+vs.length≤j) : ws <+: (put l i vs).drop j:=by
  rw [List.prefix_iff_eq_take] at h ⊢
  have hl : ws.length≤l.length - j:=by
    have:=congrArg List.length h;simp at this;omega
  rw [h]
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_take,List.getElem?_drop,List.length_take,List.length_drop]
  by_cases hk : k < min ws.length (l.length - j)
  · have hk' : k < ws.length:=by omega
    simp only [hk,hk',if_true]
    rw [put_get (by omega) (by omega)]
  · simp only [hk,if_false]
    rw [if_neg (by omega)]
theorem put_at {α : Type} {l vs : List α} {i : Nat} (hi : i≤l.length) : vs <+: (put l i vs).drop i:=by
 unfold put
 rw [List.drop_append_of_le_length (by simp <;> omega),List.drop_eq_nil_of_le (by simp <;> omega),List.nil_append]
 exact List.prefix_append _ _
theorem jd {α : Type} {l vs : List α} {i : Nat} (hi : i+vs.length≤l.length) :
  (put l i vs).length=l.length:=by
 unfold put;simp;omega
theorem jF {α : Type} {l ws vs : List α} {i j : Nat}
   (h : ws <+: l.drop j) (hji : j≤ i) (hiw : i+vs.length≤j+ws.length)
   (hl : i+vs.length≤l.length) :
   (ws.take (i - j) ++ (vs ++ ws.drop (i - j+vs.length))) <+: (put l i vs).drop j:=by
 rw [List.prefix_iff_eq_take] at h ⊢
 have hlen_ws : ws.length≤l.length - j:=by
   have:=congrArg List.length h;simp at this;omega
 have hplen : (put l i vs).length=l.length:=jd hl
 have hlen_lhs : (ws.take (i - j) ++ (vs ++ ws.drop (i - j+vs.length))).length=ws.length:=by
   simp;omega
 rw [hlen_lhs]
 apply List.ext_getElem?
 intro k
 simp only [List.getElem?_take,List.getElem?_drop]
 by_cases hk : k < ws.length
 · simp only [hk,if_true]
   by_cases h1 : k < i - j
   · rw [List.getElem?_append_left (by simp;omega),List.getElem?_take,if_pos h1]
     have hl_k : j+k < l.length:=by omega
     rw [put_get (Or.inl (by omega)) hl_k]
     have:=congrArg (fun xs => xs[k]?) h
     simpa [List.getElem?_take,List.getElem?_drop,hk] using this
   · rw [List.getElem?_append_right (by simp;omega)]
     have hlen1 : (ws.take (i - j)).length=i - j:=by simp;omega
     rw [hlen1]
     by_cases h2 : k - (i - j) < vs.length
     · rw [List.getElem?_append_left h2]
       unfold put
       rw [List.getElem?_append_right (by simp;omega)]
       simp only [List.length_take,Nat.min_eq_left (by omega : i≤l.length)]
       rw [List.getElem?_append_left (by omega)]
       congr 1;omega
     · rw [List.getElem?_append_right (by omega),List.getElem?_drop]
       have hl_k : j+k < l.length:=by omega
       rw [put_get (Or.inr (by omega)) hl_k]
       have:=congrArg (fun xs => xs[k]?) h
       have hidx : i - j+vs.length+(k - (i - j) - vs.length)=k:=by omega
       rw [hidx]
       simpa [List.getElem?_take,List.getElem?_drop,hk] using this
 · simp only [hk,if_false]
   exact List.getElem?_eq_none (by simp;omega)
def hlpSeg45' : List (BitVec 32):=ShrincsGolfCandidate.S2769.Machine.hlpSeg45.set 80 0x32500fef#32
theorem qJ : hlpSeg45'.length=82:=rfl
def hlpPackTailPatch : List (BitVec 32):=[0x1780106f#32]
def chainsPatch : List (BitVec 32):=[0x000052b7#32,0xf2828067#32]
def pathMidPatch : List (BitVec 32):=[0x000032b7#32,0x98028293#32]
def hlpPackTail' : List (BitVec 32):=ShrincsGolfCandidate.S2769.Machine.hlpPackTail.set 31 0x1780106f#32
theorem qK : hlpPackTailPatch.length=1:=rfl
theorem jf : chainsPatch.length=2:=rfl
theorem ju : pathMidPatch.length=2:=rfl
def zZ:=0x22c0306f#32
def loopCode : List (BitVec 32):=RankBoot.CwGen.sl 13 71 ++ [zZ]
theorem qO : loopCode.length=72:=rfl
def holes : List (Nat × Nat):=[(0x15e8,0x15ec),(0x15ec,0x1604),(0x19dc,0x1afc),(0x1afc,0x1c48),(0x1f90,0x20f4),(0x21f4,0x21fc),(0x2288,0x2308),(0x2310,0x2318),(0x2414,0x2460),(0x24e0,0x260c)]
def clear (a n : Nat) : Bool :=
 decide (0x1004≤a) && holes.all fun h => decide (a+4*n≤h.1) || decide (h.2≤a)
def jV : List (BitVec 32):=[0x14010113#32,0x1ec0306f#32]
def j5 : List (BitVec 32):=[0x00fdf5b7#32,0x00ff5537#32,0x4a050613#32]
def backCode : List (BitVec 32):=[0x0c80306f#32]
section CopyLoop
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
variable {im : Image} {pc : Word} {s t : F7} {a b n : Nat}
private abbrev cw (n : Nat) : Word:=BitVec.ofNat 64 n
private def zq (s : F7) (a : Nat) : Word:=s.getMem (BitVec.ofNat 64 a)
def jx : List (BitVec 32) :=
 [0x00053283#32,0x0055b023#32,0x00850513#32,0x00858593#32,0xfec518e3#32]
shrincs_block routeCopyBlock:=symRun {} jx 0x1000#64 5
abbrev jX:=[Reg.x5,.x10,.x11]
theorem j9 (hc : HJ im pc jx) (hp : s.pc=pc)
   (x : s.getReg .x10=cw a) (y : s.getReg .x11=cw b)
   {d : Nat} (z : s.getReg .x12=cw d) (aa : a%8=0) (ba : b%8=0)
   (len : a+8≤d) (lo : d≤JG) (hi : b+8≤JG) :
   ∃ t,Steps im s 5 5 t∧t.pc=(if a+8=d then pc+20 else pc) ∧
     t.getReg .x10=cw (a+8)∧t.getReg .x11=cw (b+8)∧zq t b=zq s a ∧
     RegsPreserved jX s t∧MemEqOutside [(b,b+8)] s t:=by
 have bound : JG=2^24:=rfl
 have e : s.getReg .x10+8#64=cw (a+8):=by rw [x];exact bv_ofNat_add _ 8
 have f : s.getReg .x11+8#64=cw (b+8):=by rw [y];exact bv_ofNat_add _ 8
 refine ⟨_,symRun_reloc routeCopyBlock rfl hc s hp ?_,?_,e,f,?_,SymState.regsPreserved rfl s _,?_⟩
 · simp only [Result.obligs,routeCopyBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x,y,
     BitVec.add_zero]
   constructor <;> apply accessValid_of_nat <;>
     rw [HM (by omega)] <;> omega
 · have eq : cw (a+8)=cw d↔a+8=d:=by
     rw [← BitVec.toNat_inj,cw,cw,HM (by omega),HM (by omega)]
   simp only [SymState.toState_pc,routeCopyBlock.res,E.eval,BinOp.eval,CmpOp.eval,e,z,bne_iff_ne,ne_eq,eq]
   by_cases h : a+8=d
   · rw [if_neg (by simp [h]),if_pos h];exact bv_reloc_pc0 pc 20
   · rw [if_pos h,if_neg h];simp
 · simp [zq,SymState.toState_getMem,routeCopyBlock.res,memEval,Addr.eval,E.eval,x,y,cw]
 · intro p out
   rw [SymState.toState_getMem,memEval_eq_of_ne]
   intro kv he
   simp only [routeCopyBlock.res,List.mem_singleton] at he
   subst kv
   simp only [Addr.eval,E.eval,y,BitVec.add_zero]
   rintro rfl
   simp only [List.forall_mem_singleton,cw,HM (by omega : b < 2^64)] at out
   omega
def xn (s t : F7) (a b n : Nat) : Prop :=
 ∀ k < n,zq t (b+8*k)=zq s (a+8*k)
theorem zk (hc : HJ im pc jx) (hp : s.pc=pc) (len : 0 < n)
    (x : s.getReg .x10=cw a) (y : s.getReg .x11=cw b)
    (z : s.getReg .x12=cw (a+8*n)) (aa : a%8=0) (ba : b%8=0)
    (sep : a+8*n≤b∨b+8*n≤a) (lo : a+8*n≤JG) (hi : b+8*n≤JG) :
    ∃ t,Steps im s (5*n) (5*n) t∧t.pc=pc+20 ∧
      RegsPreserved jX s t∧MemEqOutside [(b,b+8*n)] s t∧xn s t a b n:=by
  induction n generalizing a b s with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,su,pos,src,dst,get,reg,mem⟩:=j9 hc hp x y z aa ba (by omega) lo (by omega)
    by_cases h : n=0
    · subst n
      rw [if_pos (by omega)] at pos
      refine ⟨_,su,pos,reg,mem,fun k hk => ?_⟩
      obtain rfl : k=0:=by omega
      exact get
    rw [if_neg (by omega)] at pos
    obtain ⟨v,uv,pv,rv,mv,cp⟩:=ih pos (by omega) src dst
      (by rw [reg _ (by decide),z];congr 1;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show 5*(n+1)=5+5*n by omega]
    refine ⟨_,su.trans uv,pv,reg.trans rv (by decide) (by decide),?_,?_⟩
    · intro p out
      simp only [List.forall_mem_singleton] at out
      rw [mv p (by simp;omega),mem p (by simp;omega)]
    · unfold MEMORY_BYTES at hi lo
      rintro (_|k) hk
      · exact (mv (cw b) (by simp only [List.forall_mem_singleton,cw,HM (by omega : b < 2^64)];omega)).trans get
      · rw [show b+8*(k+1)=b+8+8*k by omega,show a+8*(k+1)=a+8+8*k by omega,cp k (by omega)]
        apply mem
        rw [HM (by omega)]
        simp;omega
end CopyLoop
def stubCode : List (BitVec 32) :=
 jV ++ LzSg.passBCode ++ LzSg.passCCode ++ j5 ++ jx ++ backCode
theorem qR : stubCode.length=17:=rfl
private def qX (ws : List (BitVec 32)) : List (BitVec 32) :=
 put (put (put (put (put (put (put (put (put (put (put (put (put (put ws 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1284 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 hlpSeg45') 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode) 377 hlpPackTailPatch) 1148 chainsPatch) 1219 pathMidPatch
def program (im : Image) (_pre : List Byte) : Image :=
 ⟨entry :: qX (im.code.drop 1),diskData⟩
variable {im : Image} {pre : List Byte}
theorem code_at {p : Word} {ws : List (BitVec 32)}
   (hc : HJ im p ws) (lo : clear p.toNat ws.length=true) : HJ (program im pre) p ws:=by
 obtain ⟨l,al,last,pref⟩:=hc
 refine ⟨l,al,last,?_⟩
 simp [clear,holes] at lo
 let j:=(p.toNat-0x1000)/4
 have e : (p.toNat-0x1000)/4=(j-1)+1:=by unfold j;omega
 change ws <+: (entry :: qX (im.code.drop 1)).drop _
 rw [e,List.drop_succ_cons]
 have pref' : ws <+: (im.code.drop 1).drop (j-1):=by
   rw [List.drop_drop,show 1+(j-1)=(p.toNat-0x1000)/4 by unfold j;omega];exact pref
 unfold qX
 refine qf (qf (qf (qf (qf (qf (qf (qf (qf (qf (qf (qf (qf (qf pref' ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
 · rw [qO];unfold j;omega
 · rw [qR];unfold j;omega
 · rw [FoldGen.tabCode_length];unfold j;omega
 · rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg6_length];unfold j;omega
 · rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg5a_length];unfold j;omega
 · rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg5b_length];unfold j;omega
 · rw [qJ];unfold j;omega
 · rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length];unfold j;omega
 · rw [ShrincsGolfCandidate.S2769.Machine.hlpDispB_length];unfold j;omega
 · rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length];unfold j;omega
 · rw [LzSg.genCode_length];unfold j;omega
 · rw [qK];unfold j;omega
 · rw [jf];unfold j;omega
 · rw [ju];unfold j;omega
theorem clear_of_ge {a : Nat} (n : Nat) (h : 0x260c≤a) : clear a n=true:=by
 simp [clear,holes];omega
private theorem qaa (len : im.code.length=5131) : (im.code.drop 1).length=5130:=by
 rw [List.length_drop,len]
private theorem qab (len : im.code.length=5131) : (put (im.code.drop 1) 995 loopCode).length=5130:=by
 rw [jd (by rw [qaa len,qO];decide),qaa len]
private theorem qac (len : im.code.length=5131) :
  (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode).length=5130:=by
 rw [jd (by rw [qab len,qR];decide),qab len]
private theorem qad (len : im.code.length=5131) :
  (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode).length=5130:=by
 rw [jd (by rw [qac len,FoldGen.tabCode_length];decide),qac len]
private theorem qae (len : im.code.length=5131) :
  (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6).length=5130:=by
 rw [jd (by rw [qad len,ShrincsGolfCandidate.S2769.Machine.hlpSeg6_length];decide),qad len]
private theorem qaf (len : im.code.length=5131) :
  (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1284 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a).length=5130:=by
 rw [jd (by rw [qae len,ShrincsGolfCandidate.S2769.Machine.hlpSeg5a_length];decide),qae len]
private theorem qag (len : im.code.length=5131) :
  (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1284 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b).length=5130:=by
 rw [jd (by rw [qaf len,ShrincsGolfCandidate.S2769.Machine.hlpSeg5b_length];decide),qaf len]
private theorem qah (len : im.code.length=5131) :
  (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1284 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 hlpSeg45').length=5130:=by
 rw [jd (by rw [qag len,qJ];decide),qag len]
private theorem qai (len : im.code.length=5131) :
  (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1284 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 hlpSeg45') 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA).length=5130:=by
 rw [jd (by rw [qah len,ShrincsGolfCandidate.S2769.Machine.hlpDispA_length];decide),qah len]
private theorem qaj (len : im.code.length=5131) :
  (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1284 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 hlpSeg45') 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB).length=5130:=by
 rw [jd (by rw [qai len,ShrincsGolfCandidate.S2769.Machine.hlpDispB_length];decide),qai len]
private theorem xV (len : im.code.length=5131) :
  (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1284 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 hlpSeg45') 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub).length=5130:=by
 rw [jd (by rw [qaj len,ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length];decide),qaj len]
private theorem xZ (len : im.code.length=5131) :
  (put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1284 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 hlpSeg45') 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode).length=5130:=by
 rw [jd (by rw [xV len,LzSg.genCode_length];decide),xV len]
private theorem yf (len : im.code.length=5131) :
  (put (put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1284 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 hlpSeg45') 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode) 377 hlpPackTailPatch).length=5130:=by
 rw [jd (by rw [xZ len,qK];decide),xZ len]
private theorem yi (len : im.code.length=5131) :
  (put (put (put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1284 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 hlpSeg45') 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode) 377 hlpPackTailPatch) 1148 chainsPatch).length=5130:=by
 rw [jd (by rw [yf len,jf];decide),yf len]
theorem program_length (len : im.code.length=5131) :
  (program im pre).code.length=5131:=by
 show (entry :: qX (im.code.drop 1)).length=5131
 rw [List.length_cons];unfold qX
 rw [jd (by rw [yi len,ju];decide),yi len]
private theorem jG {ws : List (BitVec 32)} {j : Nat} {l : List (BitVec 32)}
  (h : ws <+: l.drop j)
  (d1 : j+ws.length≤377∨378≤j)
  (d2 : j+ws.length≤1148∨1150≤j)
  (d3 : j+ws.length≤1219∨1221≤j) :
  ws <+: (put (put (put l 377 hlpPackTailPatch) 1148 chainsPatch) 1219 pathMidPatch).drop j :=
 qf (qf (qf h (by rw [qK];exact d1))
  (by rw [jf];exact d2)) (by rw [ju];exact d3)
theorem yL (len : im.code.length=5131) : HJ (program im pre) 0x1f90 loopCode:=by
 refine ⟨by decide,by decide,by rw [qO];decide,?_⟩
 change loopCode <+: (entry :: qX (im.code.drop 1)).drop (995+1)
 rw [List.drop_succ_cons];unfold qX
 exact jG (qf (qf (qf (qf (qf (qf (qf (qf (qf (qf (put_at (by rw [qaa len];decide)) (.inl (by rw [qO] <;> decide)))
  (.inl (by rw [qO] <;> decide))) (.inl (by rw [qO] <;> decide)))
  (.inl (by rw [qO] <;> decide))) (.inl (by rw [qO] <;> decide)))
  (.inr (by rw [qJ] <;> decide)))
  (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
  (.inl (by rw [qO] <;> decide)))
  (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
  (.inl (by rw [qO] <;> decide)))
  (.inr (by decide)) (.inl (by rw [qO];decide)) (.inl (by rw [qO];decide))
theorem qak (len : im.code.length=5131) : HJ (program im pre) 0x24e0 FoldGen.tabCode:=by
 refine ⟨by decide,by decide,by rw [FoldGen.tabCode_length];decide,?_⟩
 change FoldGen.tabCode <+: (entry :: qX (im.code.drop 1)).drop (1335+1)
 rw [List.drop_succ_cons];unfold qX
 exact jG (qf (qf (qf (qf (qf (qf (qf (qf (put_at (by rw [qac len];decide))
  (.inl (by rw [FoldGen.tabCode_length] <;> decide))) (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg5a_length] <;> decide)))
  (.inl (by rw [FoldGen.tabCode_length] <;> decide)))
  (.inr (by rw [qJ] <;> decide)))
  (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
  (.inl (by rw [FoldGen.tabCode_length] <;> decide)))
  (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
  (.inr (by rw [LzSg.genCode_length] <;> decide)))
  (.inr (by decide)) (.inr (by decide)) (.inr (by decide))
theorem yR (len : im.code.length=5131) : HJ (program im pre) 0x20b0 stubCode:=by
 refine ⟨by decide,by decide,by rw [qR];decide,?_⟩
 change stubCode <+: (entry :: qX (im.code.drop 1)).drop (1067+1)
 rw [List.drop_succ_cons];unfold qX
 exact jG (qf (qf (qf (qf (qf (qf (qf (qf (qf (put_at (by rw [qab len];decide))
  (.inl (by rw [qR] <;> decide))) (.inl (by rw [qR] <;> decide)))
  (.inl (by rw [qR] <;> decide))) (.inl (by rw [qR] <;> decide)))
  (.inr (by rw [qJ] <;> decide)))
  (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
  (.inl (by rw [qR] <;> decide)))
  (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
  (.inl (by rw [qR] <;> decide)))
  (.inr (by decide)) (.inl (by rw [qR];decide)) (.inl (by rw [qR];decide))
theorem seg6_at (len : im.code.length=5131) :
  HJ (program im pre) 0x2550 ShrincsGolfCandidate.S2769.Machine.hlpSeg6:=by
 refine ⟨by decide,by decide,by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg6_length];decide,?_⟩
 change ShrincsGolfCandidate.S2769.Machine.hlpSeg6 <+: (entry :: qX (im.code.drop 1)).drop (1363+1)
 rw [List.drop_succ_cons];unfold qX
 exact jG (qf (qf (qf (qf (qf (qf (qf (put_at (by rw [qad len];decide)) (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg5a_length] <;> decide)))
  (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg6_length] <;> decide)))
  (.inr (by rw [qJ] <;> decide)))
  (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
  (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg6_length] <;> decide)))
  (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
  (.inr (by rw [LzSg.genCode_length] <;> decide)))
  (.inr (by decide)) (.inr (by decide)) (.inr (by decide))
theorem seg5a_at (len : im.code.length=5131) : HJ (program im pre) 0x2414 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a:=by
 refine ⟨by decide,by decide,by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg5a_length];decide,?_⟩
 change ShrincsGolfCandidate.S2769.Machine.hlpSeg5a <+: (entry :: qX (im.code.drop 1)).drop (1284+1)
 rw [List.drop_succ_cons];unfold qX
 exact jG (qf (qf (qf (qf (qf (qf (put_at (by rw [qae len];decide)) (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg5a_length] <;> decide)))
  (.inr (by rw [qJ] <;> decide)))
  (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
  (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg5a_length] <;> decide)))
  (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
  (.inr (by rw [LzSg.genCode_length] <;> decide)))
  (.inr (by decide)) (.inr (by decide)) (.inr (by decide))
theorem seg5b_at (len : im.code.length=5131) : HJ (program im pre) 0x25d8 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b:=by
 refine ⟨by decide,by decide,by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg5b_length];decide,?_⟩
 change ShrincsGolfCandidate.S2769.Machine.hlpSeg5b <+: (entry :: qX (im.code.drop 1)).drop (1397+1)
 rw [List.drop_succ_cons];unfold qX
 exact jG (qf (qf (qf (qf (qf (put_at (by rw [qaf len];decide))
  (.inr (by rw [qJ] <;> decide)))
  (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
  (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg5b_length] <;> decide)))
  (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
  (.inr (by rw [LzSg.genCode_length] <;> decide)))
  (.inr (by decide)) (.inr (by decide)) (.inr (by decide))
theorem seg45_at (len : im.code.length=5131) : HJ (program im pre) 0x1afc hlpSeg45':=by
 refine ⟨by decide,by decide,by rw [qJ];decide,?_⟩
 change hlpSeg45' <+: (entry :: qX (im.code.drop 1)).drop (702+1)
 rw [List.drop_succ_cons];unfold qX
 exact jG (qf (qf (qf (qf (put_at (by rw [qag len];decide))
  (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
  (.inl (by rw [qJ] <;> decide)))
  (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
  (.inl (by rw [qJ] <;> decide)))
  (.inr (by decide)) (.inl (by rw [qJ];decide)) (.inl (by rw [qJ];decide))
theorem dispA_at (len : im.code.length=5131) : HJ (program im pre) 0x15ec ShrincsGolfCandidate.S2769.Machine.hlpDispA:=by
 refine ⟨by decide,by decide,by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length];decide,?_⟩
 change ShrincsGolfCandidate.S2769.Machine.hlpDispA <+: (entry :: qX (im.code.drop 1)).drop (378+1)
 rw [List.drop_succ_cons];unfold qX
 exact jG (qf (qf (qf (put_at (by rw [qah len];decide)) (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
  (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
  (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
  (.inr (by decide)) (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length];decide)) (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length];decide))
theorem dispB_at (len : im.code.length=5131) : HJ (program im pre) 0x25f8 ShrincsGolfCandidate.S2769.Machine.hlpDispB:=by
 refine ⟨by decide,by decide,by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispB_length];decide,?_⟩
 change ShrincsGolfCandidate.S2769.Machine.hlpDispB <+: (entry :: qX (im.code.drop 1)).drop (1405+1)
 rw [List.drop_succ_cons];unfold qX
 exact jG (qf (qf (put_at (by rw [qai len];decide))
  (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
  (.inr (by rw [LzSg.genCode_length] <;> decide)))
  (.inr (by decide)) (.inr (by decide)) (.inr (by decide))
theorem packStub_at (len : im.code.length=5131) : HJ (program im pre) 0x19dc ShrincsGolfCandidate.S2769.Machine.hlpPackStub:=by
 refine ⟨by decide,by decide,by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length];decide,?_⟩
 change ShrincsGolfCandidate.S2769.Machine.hlpPackStub <+: (entry :: qX (im.code.drop 1)).drop (630+1)
 rw [List.drop_succ_cons];unfold qX
 exact jG (qf (put_at (by rw [qaj len];decide))
  (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
  (.inr (by decide)) (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length];decide)) (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length];decide))
theorem qal (len : im.code.length=5131) : HJ (program im pre) 0x2288 LzSg.genCode:=by
 refine ⟨by decide,by decide,by rw [LzSg.genCode_length];decide,?_⟩
 change LzSg.genCode <+: (entry :: qX (im.code.drop 1)).drop (1185+1)
 rw [List.drop_succ_cons];unfold qX
 exact jG (put_at (by rw [xV len];decide))
  (.inr (by decide)) (.inr (by decide)) (.inl (by rw [LzSg.genCode_length];decide))
theorem packTail_at (len : im.code.length=5131)
  (h : HJ im 0x156c ShrincsGolfCandidate.S2769.Machine.hlpPackTail) :
  HJ (program im pre) 0x156c hlpPackTail':=by
 have hl : ShrincsGolfCandidate.S2769.Machine.hlpPackTail.length=32:=ShrincsGolfCandidate.S2769.Machine.hlpPackTail_length
 refine ⟨by decide,by decide,by rw [hlpPackTail'];simp [hl],?_⟩
 change hlpPackTail' <+: (entry :: qX (im.code.drop 1)).drop (346+1)
 rw [List.drop_succ_cons];unfold qX
 have h0 : ShrincsGolfCandidate.S2769.Machine.hlpPackTail <+: (im.code.drop 1).drop 346:=by
  rw [List.drop_drop];exact h.2.2.2
 have h1:=qf h0 (i:=995) (vs:=loopCode) (Or.inl (by rw [hl];decide))
 have h2:=qf h1 (i:=1067) (vs:=stubCode) (Or.inl (by rw [hl];decide))
 have h3:=qf h2 (i:=1335) (vs:=FoldGen.tabCode) (Or.inl (by rw [hl];decide))
 have h4:=qf h3 (i:=1363) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpSeg6) (Or.inl (by rw [hl];decide))
 have h5:=qf h4 (i:=1284) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpSeg5a) (Or.inl (by rw [hl];decide))
 have h6:=qf h5 (i:=1397) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) (Or.inl (by rw [hl];decide))
 have h7:=qf h6 (i:=702) (vs:=hlpSeg45') (Or.inl (by rw [hl];decide))
 have h8:=qf h7 (i:=378) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpDispA) (Or.inl (by rw [hl]))
 have h9:=qf h8 (i:=1405) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpDispB) (Or.inl (by rw [hl];decide))
 have h10:=qf h9 (i:=630) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpPackStub) (Or.inl (by rw [hl];decide))
 have h11:=qf h10 (i:=1185) (vs:=LzSg.genCode) (Or.inl (by rw [hl];decide))
 have h12:=jF h11 (i:=377) (vs:=hlpPackTailPatch) (by decide)
  (by rw [hl,qK]) (by rw [xZ len,qK];decide)
 have hlen_m : (ShrincsGolfCandidate.S2769.Machine.hlpPackTail.take (377 - 346) ++
   (hlpPackTailPatch ++ ShrincsGolfCandidate.S2769.Machine.hlpPackTail.drop (377 - 346+hlpPackTailPatch.length))).length=32:=by
  simp [hl,qK]
 have h13:=qf h12 (i:=1148) (vs:=chainsPatch) (Or.inl (by rw [hlen_m];decide))
 have h14:=qf h13 (i:=1219) (vs:=pathMidPatch) (Or.inl (by rw [hlen_m];decide))
 have eq : ShrincsGolfCandidate.S2769.Machine.hlpPackTail.take (377 - 346) ++
   (hlpPackTailPatch ++ ShrincsGolfCandidate.S2769.Machine.hlpPackTail.drop (377 - 346+hlpPackTailPatch.length))=hlpPackTail':=by decide
 rwa [eq] at h14
theorem chains_at (len : im.code.length=5131) {ws : List (BitVec 32)}
  (hl : ws.length=92) (h : HJ im 0x20f8 ws) :
  HJ (program im pre) 0x20f8 (ws.take 63 ++ (chainsPatch ++ ws.drop 65)):=by
 have hlen_out : (ws.take 63 ++ (chainsPatch ++ ws.drop 65)).length=92:=by
  simp [hl,jf]
 refine ⟨by decide,by decide,by rw [hlen_out];decide,?_⟩
 change (ws.take 63 ++ (chainsPatch ++ ws.drop 65)) <+: (entry :: qX (im.code.drop 1)).drop (1085+1)
 rw [List.drop_succ_cons];unfold qX
 have h0 : ws <+: (im.code.drop 1).drop 1085:=by
  rw [List.drop_drop];exact h.2.2.2
 have h1:=qf h0 (i:=995) (vs:=loopCode) (Or.inr (by rw [qO];decide))
 have h2:=qf h1 (i:=1067) (vs:=stubCode) (Or.inr (by rw [qR];decide))
 have h3:=qf h2 (i:=1335) (vs:=FoldGen.tabCode) (Or.inl (by rw [hl];decide))
 have h4:=qf h3 (i:=1363) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpSeg6) (Or.inl (by rw [hl];decide))
 have h5:=qf h4 (i:=1284) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpSeg5a) (Or.inl (by rw [hl];decide))
 have h6:=qf h5 (i:=1397) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) (Or.inl (by rw [hl];decide))
 have h7:=qf h6 (i:=702) (vs:=hlpSeg45') (Or.inr (by rw [qJ];decide))
 have h8:=qf h7 (i:=378) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpDispA) (Or.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length];decide))
 have h9:=qf h8 (i:=1405) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpDispB) (Or.inl (by rw [hl];decide))
 have h10:=qf h9 (i:=630) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpPackStub) (Or.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length];decide))
 have h11:=qf h10 (i:=1185) (vs:=LzSg.genCode) (Or.inl (by rw [hl];decide))
 have h12:=qf h11 (i:=377) (vs:=hlpPackTailPatch) (Or.inr (by rw [qK];decide))
 have h13:=jF h12 (i:=1148) (vs:=chainsPatch) (by decide)
  (by rw [hl,jf];decide) (by rw [yf len,jf];decide)
 exact qf h13 (i:=1219) (vs:=pathMidPatch) (Or.inl (by rw [show 1148 - 1085=63 from rfl,show 63+chainsPatch.length=65 from rfl] at *;rw [hlen_out];decide))
theorem pathMid_at (len : im.code.length=5131) {ws : List (BitVec 32)}
  (hl : ws.length=11) (h : HJ im 0x2308 ws) :
  HJ (program im pre) 0x2308 (ws.take 2 ++ (pathMidPatch ++ ws.drop 4)):=by
 have hlen_out : (ws.take 2 ++ (pathMidPatch ++ ws.drop 4)).length=11:=by
  simp [hl,ju]
 refine ⟨by decide,by decide,by rw [hlen_out];decide,?_⟩
 change (ws.take 2 ++ (pathMidPatch ++ ws.drop 4)) <+: (entry :: qX (im.code.drop 1)).drop (1217+1)
 rw [List.drop_succ_cons];unfold qX
 have h0 : ws <+: (im.code.drop 1).drop 1217:=by
  rw [List.drop_drop];exact h.2.2.2
 have h1:=qf h0 (i:=995) (vs:=loopCode) (Or.inr (by rw [qO];decide))
 have h2:=qf h1 (i:=1067) (vs:=stubCode) (Or.inr (by rw [qR];decide))
 have h3:=qf h2 (i:=1335) (vs:=FoldGen.tabCode) (Or.inl (by rw [hl];decide))
 have h4:=qf h3 (i:=1363) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpSeg6) (Or.inl (by rw [hl];decide))
 have h5:=qf h4 (i:=1284) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpSeg5a) (Or.inl (by rw [hl];decide))
 have h6:=qf h5 (i:=1397) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) (Or.inl (by rw [hl];decide))
 have h7:=qf h6 (i:=702) (vs:=hlpSeg45') (Or.inr (by rw [qJ];decide))
 have h8:=qf h7 (i:=378) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpDispA) (Or.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length];decide))
 have h9:=qf h8 (i:=1405) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpDispB) (Or.inl (by rw [hl];decide))
 have h10:=qf h9 (i:=630) (vs:=ShrincsGolfCandidate.S2769.Machine.hlpPackStub) (Or.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length];decide))
 have h11:=qf h10 (i:=1185) (vs:=LzSg.genCode) (Or.inr (by rw [LzSg.genCode_length]))
 have h12:=qf h11 (i:=377) (vs:=hlpPackTailPatch) (Or.inr (by rw [qK];decide))
 have h13:=qf h12 (i:=1148) (vs:=chainsPatch) (Or.inr (by rw [jf];decide))
 exact jF h13 (i:=1219) (vs:=pathMidPatch) (by decide)
  (by rw [hl,ju];decide) (by rw [yi len,ju];decide)
theorem zJ : (program im pre).code=entry :: qX (im.code.drop 1):=rfl
theorem yJ : HJ (program im pre) 0x1000 [entry]:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 show [entry] <+: List.drop 0 (program im pre).code
 rw [List.drop_zero,zJ]
 exact List.cons_prefix_cons.mpr ⟨rfl,List.nil_prefix⟩
theorem program_at (len : im.code.length=5131)
  (boot : HJ (program im pre) 0x5144 embedded) :
  HJ (program im pre) 0x1000 [entry] ∧
  Schedule (program im pre) ∧
  HJ (program im pre) 0x5368 LzSg.stage:=by
 obtain ⟨synth,stage⟩:=Fold91.split_code (a:=synthCode) (b:=LzSg.stage) boot
 rw [Fold91.next,synth_length] at stage
 exact ⟨yJ,schedule synth,stage⟩
private theorem jump {s : F7} {p : Word} {d : BitVec 21}
  (hf : fetch im s=some (.base (.JAL .x0 d)))
  (hp : s.pc+signExtend21 d=p) :
  Steps im s 1 1 (s.setPC p):=by
 have hs : ordinaryStep s (.base (.JAL .x0 d))=some (s.setPC p):=by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
 exact Steps.step hf hs (Steps.refl _)
shrincs_block stub0Block:=symRun {} jV 0x20b0#64 2
shrincs_block copyHeadBlock:=symRun {} j5 0x20d0#64 3
theorem xO : Lz.natBytes 1184 Lz.sgTabNat=Survive.wordsLE routeTab:=by decide +kernel
abbrev jP : Nat:=1+2+3+5*148+1
abbrev setupSteps:=NttBoot.bootSteps+synthSteps+LzSg.stageSteps+12169+jP
abbrev setupCycles:=NttBoot.bootCycles+synthSteps+LzSg.stageSteps+17299+jP
shrincs_block restoreBlock:=symRun {} restoreCode 0x2ff0#64 6

-- Restore the exact original data and transfer control to the original stub.
-- Only x5 is used as scratch and it is reset to its entry value, zero.
theorem restore_run {s : F7} (hc : HJ im 0x2ff0 restoreCode)
   (hp : s.pc=0x2ff0) (sp : s.getReg .x2=W 0xfff8b0)
   (hd : DataAt diskData 0xfff8b0 s) :
   ∃ t,Steps im s 6 6 t ∧ t.pc=0x20b0 ∧ t.getReg .x2=W 0xfff8b0 ∧
    t.getReg .x5=0 ∧ (∀ r,r ≠ .x5 → t.getReg r=s.getReg r) ∧
    DataAt (LzSg.dataC ++ LzSg.data) 0xfff8b0 t ∧
    (∀ q : Word,q.toNat ≠ 0xfffcf0 → q.toNat ≠ 0xfffff8 → t.getMem q=s.getMem q):=by
 have st:=symRun_sound restoreBlock hc s hp (by
   simp only [restoreBlock.res,Result.obligs,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
   all_goals decide)
 let t:=restoreBlock.res.toState s
 have mem (q : Word) : t.getMem q =
   if q=W 0xfffcf0 then 6#64 else
    if q=W 0xfffff8 then s.getMem (W 0xfffcf0) else s.getMem q:=by
   simp only [t,Result.toState_getMem,restoreBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,sp]
   all_goals rfl
 have keep (q : Word) (h1:q.toNat ≠ 0xfffcf0) (h2:q.toNat ≠ 0xfffff8) :
    t.getMem q=s.getMem q:=by
   rw [mem,if_neg (show q ≠ W 0xfffcf0 from fun e => h1 (congrArg BitVec.toNat e)),
     if_neg (show q ≠ W 0xfffff8 from fun e => h2 (congrArg BitVec.toNat e))]
 refine ⟨t,st,rfl,sp,rfl,?_,?_,keep⟩
 · intro r hr
   have pres : RegsPreserved [.x5] s t:=SymState.regsPreserved rfl s _
   exact pres r (by simpa using hr)
 · have lf : diskFront.length=1088:=Lz.natBytes_length _ _
   have lm : diskMid.length=768:=Lz.natBytes_length _ _
   have lt : diskTail.length=8:=Lz.natBytes_length _ _
   obtain ⟨front,rest⟩:=split_data (x:=diskFront) (y:=diskTail ++ diskMid) (b:=0xfffcf0)
     hd (by rw [lf]) (by rw [lf])
   obtain ⟨last,mid⟩:=split_data (b:=0xfffcf8) rest (by rw [lt]) (by rw [lt])
   have six : DataAt (Lz.natBytes 8 6) 0xfffcf0 t:=by
     intro i hi
     rw [Lz.natBytes_length] at hi
     obtain rfl : i=0:=by omega
     rw [mem]
     rfl
   have finalWord : DataAt diskTail 0xfffff8 t:=by
     intro i hi
     rw [lt] at hi
     obtain rfl : i=0:=by omega
     rw [mem]
     exact last 0 (by rw [lt];decide)
   have pf : DataAt diskFront 0xfff8b0 t:=keep_data front
     (fun q _ hi => keep q (by omega) (by omega)) (by rw [lf];decide)
   have pm : DataAt diskMid 0xfffcf8 t:=keep_data mid
     (fun q lo hi => keep q (by omega) (by omega)) (by rw [lm];decide)
   rw [disk_decode]
   exact joinData pf (joinData six (joinData pm finalWord (by rw [lm]) (by rw [lm]))
     rfl rfl) (by rw [lf]) (by rw [lf])
theorem startup {raw : F7} (len : im.code.length=5131)
   (boot : HJ (program im pre) 0x5144 embedded)
   (bR1 : HJ (program im pre) 0x576c Lz.bR1) (bR2 : HJ (program im pre) 0x588c Lz.bR2)
   (bgen : HJ (program im pre) 0x266c Lz.bEnd)
   (driverAt : HJ (program im pre) 0x1604 (NttBoot.driver rear))
   (np : pre.length=4896) (full : pre ++ FoldStream.dst=SigWindow.dst)
   (restoreAt : HJ (program im pre) 0x2ff0 restoreCode)
   (hp : raw.pc=0x1000) (sp : raw.getReg .x2=W 0xfff8b0)
   (blank : Blank raw) (disk : DataAt diskData 0xfff8b0 raw)
   (zero : ∀ a : Word,0xff2970≤a.toNat→(a.toNat < 0xfff8b0∨0x1000000≤a.toNat) →
    raw.getMem a=0#64) :
   ∃ t steps cost,Steps (program im pre) raw steps cost t ∧
    steps≤setupSteps∧cost≤setupCycles ∧
    t.pc=0x13dc∧t.getReg .x2=W 0xfe05f0 ∧
    DataAt (Ntt.data ++ List.replicate 8 0 ++ (pre ++ FoldStream.dst ++ tables ++ fixedTail)) 0xfe05f0 t ∧
    RouteTabAt t ∧
    MemEqOutside [(0xfdf000,0x1000000)] raw t:=by
 have hm : JG=2 ^ 24:=rfl
 obtain ⟨hf,h,hs⟩:=program_at (pre:=pre) len boot
 have hst:=yR (pre:=pre) len
 have hs0 : HJ (program im pre) 0x20b0#64 jV:=CodeAt.sub hst 0 2 (by decide)
 have hpB : HJ (program im pre) 0x20b8#64 LzSg.passBCode:=CodeAt.sub hst 2 1 (by decide)
 have hpC : HJ (program im pre) 0x20bc#64 LzSg.passCCode:=CodeAt.sub hst 3 5 (by decide)
 have hcH : HJ (program im pre) 0x20d0#64 j5:=CodeAt.sub hst 8 3 (by decide)
 have hcM : HJ (program im pre) 0x20dc#64 jx:=CodeAt.sub hst 11 5 (by decide)
 have hcB : HJ (program im pre) 0x20f0#64 backCode:=CodeAt.sub hst 16 1 (by decide)
 have dec : decodeInstruction entry=some (.base (.JAL .x0 8176#21)):=rfl
 have enter : Steps (program im pre) raw 1 1 (raw.setPC 0x2ff0) :=
   jump ((CodeAt.fetch_at hf 0 entry rfl raw hp).trans dec) (by rw [hp];rfl)
 obtain ⟨s,unpacked,atStub,hr0,_,_,ld0,frame⟩:=restore_run restoreAt
   (s:=raw.setPC 0x2ff0) rfl sp disk
 have su00 : Steps (program im pre) raw 7 7 s:=enter.trans unpacked
 have empty0 : Blank s:=by
   intro q lo hi
   have eq : (W q).toNat=q:=HM (by omega)
   exact (frame _ (by omega) (by omega)).trans (blank q lo hi)
 have hz (a : Word) (lo : 0xff2970≤a.toNat) (out : a.toNat < 0xfff8b0∨0x1000000≤a.toNat) :
     s.getMem a=0#64:=(frame a (by omega) (by omega)).trans (zero a lo out)
 obtain ⟨dC,dD⟩:=split_data (b:=0xfff9f0) ld0 (by rw [LzSg.dataC_length]) (by rw [LzSg.dataC_length])
 have st0:=symRun_sound stub0Block hs0 s atStub (by simp only [stub0Block.res,Result.obligs,Oblig.all])
 let u0:=stub0Block.res.toState s
 have u0pc : u0.pc=0x52a0#64:=rfl
 have u0_2 : u0.getReg .x2=W 0xfff9f0:=by
   rw [show u0.getReg .x2=s.getReg .x2+BitVec.ofNat 64 320 from rfl,hr0];rfl
 have u0mem : ∀ q,u0.getMem q=s.getMem q:=fun q =>
   SymState.memEq_of_nil (st:=stub0Block.res.st) rfl s _ q
 have tabAt : HJ (program im pre) 0x24e0 FoldGen.tabCode:=qak len
 obtain ⟨f,sf,fp,f2,fd,fm⟩:=FoldGen.sg_fold_run h.foldGlue tabAt u0 u0pc u0_2
   (fun i hi => (u0mem _).trans (dD i hi))
   (fun a lo hi => (u0mem _).trans (hz a (by omega) (.inl (by omega))))
 rw [← FoldGen.sg_fold_bytes] at fd
 have fm' (q : Word) (hq : q.toNat < 0xff3c90∨0xff4a40≤q.toNat) : f.getMem q=s.getMem q :=
   (fm q hq).trans (u0mem q)
 have hall : DataAt (Lz.natBytes (320+1552) Lz.sgNatAll) 0xfff8b0 f:=by
   rw [LzSg.dataAll_eq]
   intro i hi
   rw [List.length_append,LzSg.dataC_length,LzSg.data_length] at hi
   exact (fm' _ (.inr (by rw [HM (by omega)];omega))).trans (ld0 i (by
    rw [List.length_append,LzSg.dataC_length,LzSg.data_length];exact hi))
 obtain ⟨u,k,cg,hk,hkc,uk,up,ld,lc,lt,um⟩ :=
   LzSg.run hs (CodeAt.sub h.prepare 0 3 (by decide)) hpB hpC (qal len) bR1 bR2 bgen
    SigWindow.dst_len dst_match RankBoot.sgCompact_len comp_match f fp f2 hall fd
    (fun a lo hor => (fm' a (by omega)).trans (hz a lo (by omega)))
 have hk' : k≤97865:=hk
 have hkc' : cg≤97865:=hkc
 rw [xO] at lt
 have st1:=symRun_sound copyHeadBlock hcH u up (by simp only [copyHeadBlock.res,Result.obligs,Oblig.all])
 let u1:=copyHeadBlock.res.toState u
 have u1pc : u1.pc=0x20dc#64:=rfl
 have u1_10 : u1.getReg .x10=cw 0xff5000:=rfl
 have u1_11 : u1.getReg .x11=cw 0xfdf000:=rfl
 have u1_12 : u1.getReg .x12=cw (0xff5000+8*148):=rfl
 have u1mem : ∀ q,u1.getMem q=u.getMem q:=SymState.memEq_of_nil (st:=copyHeadBlock.res.st) rfl u _
 obtain ⟨u2,su2,u2pc,_,u2m,u2c⟩:=zk (n:=148) hcM u1pc (by decide) u1_10 u1_11 u1_12
   (by decide) (by decide) (by decide) (by decide) (by decide)
 have decB : decodeInstruction 0x0c80306f#32=some (.base (.JAL .x0 12488#21)):=rfl
 have hfB : fetch (program im pre) u2=some (.base (.JAL .x0 12488#21)) :=
   (CodeAt.fetch_at hcB 0 0x0c80306f#32 rfl u2 (u2pc.trans (by decide))).trans decB
 have su3 : Steps (program im pre) u2 1 1 (u2.setPC 0x51b8):=jump hfB (by rw [u2pc];rfl)
 let u3:=u2.setPC 0x51b8
 have u3m : ∀ q : Word,(q.toNat < 0xfdf000∨0xfdf4a0≤q.toNat)→u3.getMem q=u.getMem q:=by
   intro q hq
   simp only [u3,MachineState.getMem_setPC]
   rw [u2m q (by
    intro r hr;rw [List.mem_singleton] at hr;subst hr;simp only;omega),u1mem]
 have route3 : RouteTabAt u3:=by
   intro i hi
   have hc:=u2c i hi
   unfold zq at hc
   simp only [u3,MachineState.getMem_setPC]
   rw [hc,u1mem]
   exact RankBoot.CwGen.dataAt_word lt (by rw [routeTab_length];exact hi)
 have su : Steps (program im pre) raw (7+2+12169+k+3+5*148+1) (7+2+17299+cg+3+5*148+1) u3 :=
   (((((su00.trans st0).trans sf).trans uk).trans st1).trans su2).trans su3
 have um' (q : Word) (hq : q.toNat < 0xfdf000∨0x1000000≤q.toNat) :
    u3.getMem q=s.getMem q :=
   (u3m q (by omega)).trans ((um q (by simp;omega)).trans (fm' q (by omega)))
 have empty : Blank u3:=by
   intro q lq uq
   have hq : (W q).toNat=q:=HM (by omega)
   rw [u3m _ (.inr (by rw [hq];omega)),um _ (by simp;omega),fm' _ (.inl (by rw [hq];omega))]
   exact empty0 q lq uq
 have ld3 : DataAt SigWindow.dst 0xff2970 u3:=keep_data ld (fun x lo hi => u3m x (.inr (by
   rw [SigWindow.dst_len] at hi;omega))) (by rw [SigWindow.dst_len];decide)
 have lc3 : DataAt RankBoot.sgCompact 0xfffb20 u3:=keep_data lc (fun x lo hi => u3m x (.inr (by
   omega))) (by rw [RankBoot.sgCompact_len];decide)
 have hg:=yL (pre:=pre) len
 have hloop : HJ (program im pre) 0x1f90 (RankBoot.CwGen.sl 13 71):=CodeAt.sub hg 0 71 (by decide)
 have hback : HJ (program im pre) 0x20ac [zZ]:=CodeAt.sub hg 71 1 (by decide)
 obtain ⟨v,uv,vp,vr,vz,vd,vm⟩:=restore (s:=u3) h rfl empty ld3 lc3 np hloop hback full
 obtain ⟨x,i,c,vx,hi,hc',xp,xr,xd,xm⟩ :=
   install (s:=v) (a:=0xfe05f0) (suffix:=pre ++ FoldStream.dst ++ tables ++ fixedTail) driverAt ⟨2096368#21,rfl,rfl⟩ vp vr (by decide)
    (by rw [List.length_append,List.length_append,List.length_append,np,FoldStream.dst_len,table_bytes,tail_len];decide) vz vd
 refine ⟨x,_,_,(su.trans uv).trans vx,?_,?_,xp,xr,xd,?_,?_⟩
 · unfold setupSteps synthSteps bootSteps LzSg.stageSteps jP;omega
 · unfold setupCycles synthSteps bootCycles LzSg.stageSteps jP;omega
 · refine route3.keep fun q lo hi => ?_
   have out : q.toNat < 0xfe05f0∨0x1000000≤q.toNat := .inl (by omega)
   exact (xm q (by simp;omega)).trans (vm q (by simp;omega))
 · intro q hq
   have out : q.toNat < 0xfdf000∨0x1000000≤q.toNat:=hq _ (List.mem_cons_self ..)
   exact (xm q (by simp at hq ⊢;omega)).trans ((vm q (by simp at hq ⊢;omega)).trans
     ((um' q out).trans (frame q (by omega) (by omega))))
end ShrincsGolfCandidate.S2769.Machine.DpBoot

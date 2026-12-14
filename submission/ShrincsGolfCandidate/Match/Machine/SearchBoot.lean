-- Modified from Yukon 6d5b009a (jackylee0424). Proved the new padding loop and row transitions by symbolic execution.
import ShrincsGolfCandidate.Match.Machine.BootTrace
import ShrincsGolfCandidate.Match.Machine.ImgSign

namespace ShrincsGolfCandidate.S2769.Machine.BootTrace
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
set_option Elab.async false

def part0 : List (BitVec 32) := [
  0x00014403#32, 0x00114483#32, 0x00214503#32, 0x00314583#32, 0x00251513#32, 0x00a1b023#32, 0x00b1b423#32, 0x0024d613#32, 0x00761693#32, 0x40c686b3#32,
  0x00d1b823#32, 0xffd48713#32, 0x00e03733#32, 0x1240106f#32
]
def part13 : List (BitVec 32) := [
  0x00e1bc23#32, 0x0201b023#32, 0x0201b423#32, 0x0201b823#32, 0x0201bc23#32, 0x04018193#32, 0x00190937#32, 0x005b89b7#32, 0x00100a13#32, 0x00100a93#32,
  0x00300c93#32, 0x00410b13#32, 0x000b5b83#32, 0x002b0b13#32, 0x0540006f#32
]
def part27 : List (BitVec 32) := [
  0x015a1a63#32, 0x00900c13#32, 0x01949a63#32, 0x01600c13#32, 0x00000663#32, 0x00fbfc13#32, 0x004bdb93#32, 0x03000593#32, 0x037585b3#32, 0x008a1463#32,
  0x0015d593#32, 0x014592b3#32, 0x40590533#32, 0x00590933#32, 0xffdc0313#32, 0x006a96b3#32, 0xfff68693#32, 0x014c0333#32, 0x006a9333#32, 0x40698733#32,
  0x00098893#32, 0x635a18e3#32, 0x00070893#32, 0x620006e3#32
]
def part51 : List (BitVec 32) := [
  0x00131313#32, 0x006989b3#32, 0x41440833#32, 0x02061063#32, 0x00080463#32, 0xfff80813#32, 0x01c81813#32, 0x00c49393#32, 0x00780833#32, 0x20080813#32,
  0x440004e3#32, 0xffd80813#32, 0x4350006f#32
]
def part63 : List (BitVec 32) := [
  0x00084e63#32, 0x01c81813#32, 0x60080813#32, 0x010a0393#32, 0x007a93b3#32, 0x40780833#32, 0x00000a63#32, 0x00180813#32, 0x41000833#32, 0x01c81813#32,
  0x50080813#32, 0x00a00393#32, 0x007a1463#32, 0xe0088893#32, 0x03949463#32, 0x00700393#32, 0x007a1c63#32, 0x2ee00313#32, 0x00331313#32, 0x406888b3#32,
  0x00131313#32, 0x406989b3#32, 0x008a1463#32, 0x9c088893#32, 0x00a1b023#32, 0x00b1b423#32, 0x0171b823#32, 0x00d1bc23#32, 0x02e1b023#32, 0x0381b423#32,
  0xc85ff06f#32
]
def part93 : List (BitVec 32) := [
  0x0301b823#32, 0x0311bc23#32, 0x04018193#32, 0x001a0a13#32, 0x01446463#32, 0xfacfe06f#32, 0x0590006f#32
]
/-- Byte 23 gives the padding length. Fill up to the exclusive end in x7.
The output cursor and the next descriptor are 1152 bytes apart only after row 6. -/
def part98 : List (BitVec 32) := [
  0x01714383#32, 0x007183b3#32, 0x96338663#32, 0x0001b023#32, 0x00818193#32, 0xff5ff06f#32
]
def advanceRow : List (BitVec 32) := [
  0x01810113#32, 0x7b40006f#32
]
def finishRow : List (BitVec 32) := [
  0x48018393#32, 0xfa239663#32
]
def restartRow : List (BitVec 32) := [
  0xcedfd06f#32
]
def tableParts : Pieces := [
  (0x12b4#64, part0),
  (0x240c#64, part13),
  (0x2498#64, part27),
  (0x331c#64, part51),
  (0x3f80#64, part63),
  (0x3c7c#64, part93),
  (0x44ec#64, part98),
  (0x3660#64, advanceRow),
  (0x3e18#64, finishRow),
  (0x35c8#64, restartRow)]
def pars : List Word := [
  0x8aec221f08800009#64, 0x6980938181a341b#64, 0x8304070477#64, 0x8b5c223603f8010a#64, 0x6b80958184a345b#64, 0x33009304270497#64, 0x8b4c223605400608#64, 0xe1b05070937344b#64,
  0x5300f3#64, 0x5ddb1c5c05670309#64, 0x78709e80d08222a#64, 0x5300c30727#64, 0x8b4c223605100406#64, 0x53018321fb344b#64, 0xc000000000000000#64, 0x8b4c223605200507#64,
  0x113113b0937344b#64, 0x8000000000000053#64, 0x8e3c23bc08800209#64, 0x7680cc9185a34cb#64, 0x8303e703b6#64
]
def Header (s : MachineState) := DataAt s 0xfffd48 pars 21

theorem seed_load {s t : MachineState} (h : Header s) {d : Nat} (f : Frames s t 0xffe7f0 d)
    (hd : d ≤ 0xfff970) (i : Nat) (hi : i < 21) :
    t.getMem (BitVec.ofNat 64 (0xfffd48 + 8*i)) = pars.getD i 0 := by
  rw [f _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
  exact h i hi
shrincs_block row0 := follow tableParts 0x12b4#64 0x3e20#64 300 0x12b4#64 (seed 0xfffd48#64 0xffe7f0#64 0x8aec221f08800009#64 0x6980938181a341b#64 0x8304070477#64)
private theorem memory0 : row0.res.st.mem = outputs 0xffe7f0 ((msWords.drop 0).take 80) ++
    (seed 0xfffd48#64 0xffe7f0#64 0x8aec221f08800009#64 0x6980938181a341b#64 0x8304070477#64).mem := by shrincs_kernel_rfl
private theorem range0 : fixedRange 0xffe7f0 0xffea70 (outputs 0xffe7f0 ((msWords.drop 0).take 80)) = true := by decide +kernel
private theorem match0 : ∀ i < 80, readOut (outputs 0xffe7f0 ((msWords.drop 0).take 80)) (BitVec.ofNat 64 (0xffe7f0+8*i)) = some (((msWords.drop 0).take 80).getD i 0) := by decide +kernel
shrincs_block row1 := follow tableParts 0x12b4#64 0x3e20#64 300 0x12b4#64 (seed 0xfffd60#64 0xffea70#64 0x8b5c223603f8010a#64 0x6b80958184a345b#64 0x33009304270497#64)
private theorem memory1 : row1.res.st.mem = outputs 0xffea70 ((msWords.drop 80).take 88) ++
    (seed 0xfffd60#64 0xffea70#64 0x8b5c223603f8010a#64 0x6b80958184a345b#64 0x33009304270497#64).mem := by shrincs_kernel_rfl
private theorem range1 : fixedRange 0xffea70 0xffed30 (outputs 0xffea70 ((msWords.drop 80).take 88)) = true := by decide +kernel
private theorem match1 : ∀ i < 88, readOut (outputs 0xffea70 ((msWords.drop 80).take 88)) (BitVec.ofNat 64 (0xffea70+8*i)) = some (((msWords.drop 80).take 88).getD i 0) := by decide +kernel
shrincs_block row2 := follow tableParts 0x12b4#64 0x3e20#64 300 0x12b4#64 (seed 0xfffd78#64 0xffed30#64 0x8b4c223605400608#64 0xe1b05070937344b#64 0x5300f3#64)
private theorem memory2 : row2.res.st.mem = outputs 0xffed30 ((msWords.drop 168).take 72) ++
    (seed 0xfffd78#64 0xffed30#64 0x8b4c223605400608#64 0xe1b05070937344b#64 0x5300f3#64).mem := by shrincs_kernel_rfl
private theorem range2 : fixedRange 0xffed30 0xffef70 (outputs 0xffed30 ((msWords.drop 168).take 72)) = true := by decide +kernel
private theorem match2 : ∀ i < 72, readOut (outputs 0xffed30 ((msWords.drop 168).take 72)) (BitVec.ofNat 64 (0xffed30+8*i)) = some (((msWords.drop 168).take 72).getD i 0) := by decide +kernel
shrincs_block row3 := follow tableParts 0x12b4#64 0x3e20#64 300 0x12b4#64 (seed 0xfffd90#64 0xffef70#64 0x5ddb1c5c05670309#64 0x78709e80d08222a#64 0x5300c30727#64)
private theorem memory3 : row3.res.st.mem = outputs 0xffef70 ((msWords.drop 240).take 80) ++
    (seed 0xfffd90#64 0xffef70#64 0x5ddb1c5c05670309#64 0x78709e80d08222a#64 0x5300c30727#64).mem := by shrincs_kernel_rfl
private theorem range3 : fixedRange 0xffef70 0xfff1f0 (outputs 0xffef70 ((msWords.drop 240).take 80)) = true := by decide +kernel
private theorem match3 : ∀ i < 80, readOut (outputs 0xffef70 ((msWords.drop 240).take 80)) (BitVec.ofNat 64 (0xffef70+8*i)) = some (((msWords.drop 240).take 80).getD i 0) := by decide +kernel
shrincs_block row4 := follow tableParts 0x12b4#64 0x3e20#64 300 0x12b4#64 (seed 0xfffda8#64 0xfff1f0#64 0x8b4c223605100406#64 0x53018321fb344b#64 0xc000000000000000#64)
private theorem memory4 : row4.res.st.mem = outputs 0xfff1f0 ((msWords.drop 320).take 80) ++
    (seed 0xfffda8#64 0xfff1f0#64 0x8b4c223605100406#64 0x53018321fb344b#64 0xc000000000000000#64).mem := by shrincs_kernel_rfl
private theorem range4 : fixedRange 0xfff1f0 0xfff470 (outputs 0xfff1f0 ((msWords.drop 320).take 80)) = true := by decide +kernel
private theorem match4 : ∀ i < 80, readOut (outputs 0xfff1f0 ((msWords.drop 320).take 80)) (BitVec.ofNat 64 (0xfff1f0+8*i)) = some (((msWords.drop 320).take 80).getD i 0) := by decide +kernel
shrincs_block row5 := follow tableParts 0x12b4#64 0x3e20#64 300 0x12b4#64 (seed 0xfffdc0#64 0xfff470#64 0x8b4c223605200507#64 0x113113b0937344b#64 0x8000000000000053#64)
private theorem memory5 : row5.res.st.mem = outputs 0xfff470 ((msWords.drop 400).take 80) ++
    (seed 0xfffdc0#64 0xfff470#64 0x8b4c223605200507#64 0x113113b0937344b#64 0x8000000000000053#64).mem := by shrincs_kernel_rfl
private theorem range5 : fixedRange 0xfff470 0xfff6f0 (outputs 0xfff470 ((msWords.drop 400).take 80)) = true := by decide +kernel
private theorem match5 : ∀ i < 80, readOut (outputs 0xfff470 ((msWords.drop 400).take 80)) (BitVec.ofNat 64 (0xfff470+8*i)) = some (((msWords.drop 400).take 80).getD i 0) := by decide +kernel
shrincs_block row6 := follow tableParts 0x12b4#64 0x3e20#64 300 0x12b4#64 (seed 0xfffdd8#64 0xfff6f0#64 0x8e3c23bc08800209#64 0x7680cc9185a34cb#64 0x8303e703b6#64)
private theorem memory6 : row6.res.st.mem = outputs 0xfff6f0 ((msWords.drop 480).take 80) ++
    (seed 0xfffdd8#64 0xfff6f0#64 0x8e3c23bc08800209#64 0x7680cc9185a34cb#64 0x8303e703b6#64).mem := by shrincs_kernel_rfl
private theorem range6 : fixedRange 0xfff6f0 0xfff970 (outputs 0xfff6f0 ((msWords.drop 480).take 80)) = true := by decide +kernel
private theorem match6 : ∀ i < 80, readOut (outputs 0xfff6f0 ((msWords.drop 480).take 80)) (BitVec.ofNat 64 (0xfff6f0+8*i)) = some (((msWords.drop 480).take 80).getD i 0) := by decide +kernel

theorem costs : row0.res.steps + row1.res.steps + row2.res.steps + row3.res.steps + row4.res.steps + row5.res.steps + row6.res.steps ≤ 4000 ∧
    row0.res.cycles + row1.res.cycles + row2.res.cycles + row3.res.cycles + row4.res.cycles + row5.res.cycles + row6.res.cycles ≤ 4000 := by decide +kernel

theorem search_tables {img : Image} (hc : Installed img tableParts)
    (s0 : MachineState) (pc0 : s0.pc = 0x12b4#64) (rs0 : s0.getReg .x2 = 0xfffd48#64)
    (rd0 : s0.getReg .x3 = 0xffe7f0#64) (h : Header s0) :
    ∃ t n c, Steps img s0 n c t ∧ n ≤ 4000 ∧ c ≤ 4000 ∧ t.pc = 0x3e20#64 ∧
      t.getReg .x2 = 0xfffdf0#64 ∧ Frames s0 t 0xffe7f0 0xfff970 ∧ DataAt t 0xffe7f0 msWords 560 := by
  have f0 : Frames s0 s0 0xffe7f0 0xffe7f0 := fun _ _ => rfl
  obtain ⟨s1, st0, pc1, rs1, rd1, g0, data0⟩ :=
    segment (dst := 0xffe7f0) hc row0 0x12b4#64 80 ((msWords.drop 0).take 80)
      rfl rfl rfl memory0 range0 match0 s0 pc0 rs0 rd0
      (seed_load h f0 (by decide) 0 (by decide))
      (seed_load h f0 (by decide) 1 (by decide))
      (seed_load h f0 (by decide) 2 (by decide))
  have f1 : Frames s0 s1 0xffe7f0 0xffea70 := compose f0 g0 (by decide) (by decide)
  obtain ⟨s2, st1, pc2, rs2, rd2, g1, data1⟩ :=
    segment (dst := 0xffea70) hc row1 0x12b4#64 88 ((msWords.drop 80).take 88)
      rfl rfl rfl memory1 range1 match1 s1 pc1 rs1 rd1
      (seed_load h f1 (by decide) 3 (by decide))
      (seed_load h f1 (by decide) 4 (by decide))
      (seed_load h f1 (by decide) 5 (by decide))
  have f2 : Frames s0 s2 0xffe7f0 0xffed30 := compose f1 g1 (by decide) (by decide)
  obtain ⟨s3, st2, pc3, rs3, rd3, g2, data2⟩ :=
    segment (dst := 0xffed30) hc row2 0x12b4#64 72 ((msWords.drop 168).take 72)
      rfl rfl rfl memory2 range2 match2 s2 pc2 rs2 rd2
      (seed_load h f2 (by decide) 6 (by decide))
      (seed_load h f2 (by decide) 7 (by decide))
      (seed_load h f2 (by decide) 8 (by decide))
  have f3 : Frames s0 s3 0xffe7f0 0xffef70 := compose f2 g2 (by decide) (by decide)
  obtain ⟨s4, st3, pc4, rs4, rd4, g3, data3⟩ :=
    segment (dst := 0xffef70) hc row3 0x12b4#64 80 ((msWords.drop 240).take 80)
      rfl rfl rfl memory3 range3 match3 s3 pc3 rs3 rd3
      (seed_load h f3 (by decide) 9 (by decide))
      (seed_load h f3 (by decide) 10 (by decide))
      (seed_load h f3 (by decide) 11 (by decide))
  have f4 : Frames s0 s4 0xffe7f0 0xfff1f0 := compose f3 g3 (by decide) (by decide)
  obtain ⟨s5, st4, pc5, rs5, rd5, g4, data4⟩ :=
    segment (dst := 0xfff1f0) hc row4 0x12b4#64 80 ((msWords.drop 320).take 80)
      rfl rfl rfl memory4 range4 match4 s4 pc4 rs4 rd4
      (seed_load h f4 (by decide) 12 (by decide))
      (seed_load h f4 (by decide) 13 (by decide))
      (seed_load h f4 (by decide) 14 (by decide))
  have f5 : Frames s0 s5 0xffe7f0 0xfff470 := compose f4 g4 (by decide) (by decide)
  obtain ⟨s6, st5, pc6, rs6, rd6, g5, data5⟩ :=
    segment (dst := 0xfff470) hc row5 0x12b4#64 80 ((msWords.drop 400).take 80)
      rfl rfl rfl memory5 range5 match5 s5 pc5 rs5 rd5
      (seed_load h f5 (by decide) 15 (by decide))
      (seed_load h f5 (by decide) 16 (by decide))
      (seed_load h f5 (by decide) 17 (by decide))
  have f6 : Frames s0 s6 0xffe7f0 0xfff6f0 := compose f5 g5 (by decide) (by decide)
  obtain ⟨s7, st6, pc7, rs7, rd7, g6, data6⟩ :=
    segment (dst := 0xfff6f0) hc row6 0x3e20#64 80 ((msWords.drop 480).take 80)
      rfl rfl rfl memory6 range6 match6 s6 pc6 rs6 rd6
      (seed_load h f6 (by decide) 18 (by decide))
      (seed_load h f6 (by decide) 19 (by decide))
      (seed_load h f6 (by decide) 20 (by decide))
  have f7 : Frames s0 s7 0xffe7f0 0xfff970 := compose f6 g6 (by decide) (by decide)
  refine ⟨_, _, _, ((((((st0.trans st1).trans st2).trans st3).trans st4).trans st5).trans st6), costs.1, costs.2, pc7, rs7, f7, ?_⟩
  have tail6 : DataAt s7 0xfff6f0 (msWords.drop 480) 80 := data6
  have fr6 : Frames s6 s7 0xfff6f0 0xfff970 := g6
  have tail5 : DataAt s7 0xfff470 (msWords.drop 400) 160 := by
    exact contig (n := 80) (m := 80) data5 tail6 fr6 (by decide)
  have fr5 : Frames s5 s7 0xfff470 0xfff970 := compose g5 fr6 (by decide) (by decide)
  have tail4 : DataAt s7 0xfff1f0 (msWords.drop 320) 240 := by
    exact contig (n := 80) (m := 160) data4 tail5 fr5 (by decide)
  have fr4 : Frames s4 s7 0xfff1f0 0xfff970 := compose g4 fr5 (by decide) (by decide)
  have tail3 : DataAt s7 0xffef70 (msWords.drop 240) 320 := by
    exact contig (n := 80) (m := 240) data3 tail4 fr4 (by decide)
  have fr3 : Frames s3 s7 0xffef70 0xfff970 := compose g3 fr4 (by decide) (by decide)
  have tail2 : DataAt s7 0xffed30 (msWords.drop 168) 392 := by
    exact contig (n := 72) (m := 320) data2 tail3 fr3 (by decide)
  have fr2 : Frames s2 s7 0xffed30 0xfff970 := compose g2 fr3 (by decide) (by decide)
  have tail1 : DataAt s7 0xffea70 (msWords.drop 80) 480 := by
    exact contig (n := 88) (m := 392) data1 tail2 fr2 (by decide)
  have fr1 : Frames s1 s7 0xffea70 0xfff970 := compose g1 fr2 (by decide) (by decide)
  exact contig (n := 80) (m := 480) data0 tail1 fr1 (by decide)
end ShrincsGolfCandidate.S2769.Machine.BootTrace

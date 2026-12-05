import ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayerData
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreePad
import ShrincsGolfCandidate.Bgs4.TopCacheRowsCost

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire
open Machine.Rv Machine.Base Machine.BuildTree
open CarryCachedLayerData
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

abbrev PC (i : Nat) : Word := base + BitVec.ofNat 64 (4 * i)

structure Layout (image : Image) : Prop where
  codeAt : CodeAt image base code
  runChain : CodeAt image 0x1c78#64 runChainCode
  writeSig : CodeAt image 0x1d54#64 writeSigNodeCode
  houtRed : CodeAt image 0x1d18#64 houtRedCode

theorem Layout.slice {image : Image} (lay : Layout image) (i n : Nat) (hn : i + n ≤ 268) :
    CodeAt image (PC i) ((code.drop i).take n) :=
  CodeAt.sub lay.codeAt i n (by rw [code_length]; exact hn)

theorem Layout.leaf {image : Image} (lay : Layout image) :
    HtLeafLayout image base 0x1c78#64 0x1d54#64 0x1d18#64 where
  hBaseAl := by decide
  hSeg0a := lay.slice 0 15 (by decide)
  hSeg0b := lay.slice 16 59 (by decide)
  hSeg1 := lay.slice 76 7 (by decide)
  hSeg2 := lay.slice 84 9 (by decide)
  hSeg3 := lay.slice 94 3 (by decide)
  hSeg4 := lay.slice 98 47 (by decide)
  hSeg5 := lay.slice 146 6 (by decide)
  hRunChain := lay.runChain
  hWriteSig := lay.writeSig
  hHoutRed := lay.houtRed
  hCallRC1 := fun s hpc => jal_step_of_word (w := 0xe94fe0ef#32) (off := 0x1fe694#21)
    (CodeAt.fetch_at lay.codeAt 75 _ rfl s hpc) rfl hpc (by decide) (by decide)
  hCallWSN1 := fun s hpc => jal_step_of_word (w := 0xf50fe0ef#32) (off := 0x1fe750#21)
    (CodeAt.fetch_at lay.codeAt 83 _ rfl s hpc) rfl hpc (by decide) (by decide)
  hCallRC2 := fun s hpc => jal_step_of_word (w := 0xe4cfe0ef#32) (off := 0x1fe64c#21)
    (CodeAt.fetch_at lay.codeAt 93 _ rfl s hpc) rfl hpc (by decide) (by decide)
  hCallRC3 := fun s hpc => jal_step_of_word (w := 0xe3cfe0ef#32) (off := 0x1fe63c#21)
    (CodeAt.fetch_at lay.codeAt 97 _ rfl s hpc) rfl hpc (by decide) (by decide)
  hCallHR1 := fun s hpc => jal_step_of_word (w := 0xe1cfe0ef#32) (off := 0x1fe61c#21)
    (CodeAt.fetch_at lay.codeAt 145 _ rfl s hpc) rfl hpc (by decide) (by decide)
  hPad := ⟨PC 216, lay.slice 216 40 (by decide),
    fun s hpc => by
      have hf : fetch image s = some (.base (.BGEU .x22 .x5 0x324#13)) := by
        rw [CodeAt.fetch_at lay.codeAt 15 _ (show code[15]? = some 0x325b7263#32 from rfl) s hpc]; rfl
      have hs := Steps.of_bgeu hf
      rwa [hpc, show PC 15 + 4#64 = PC 16 by decide,
        show PC 15 + signExtend13 0x324#13 = PC 216 by decide] at hs,
    fun s hpc => by
      have hpc' : s.pc = PC 256 := hpc
      have hf : fetch image s = some (.base (.JAL .x0 0x1ffdbc#21)) := by
        rw [CodeAt.fetch_at lay.codeAt 256 _ (show code[256]? = some 0xdbdff06f#32 from rfl) s hpc']; rfl
      have hs := Steps.of_j0 hf
      rwa [hpc', show PC 256 + signExtend21 0x1ffdbc#21 = PC 111 by decide] at hs⟩

end ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer

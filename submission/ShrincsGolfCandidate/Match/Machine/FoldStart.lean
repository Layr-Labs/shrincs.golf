-- Modified 2026-12-21 (Yukon, S4a: the four layer drivers share one NTT front and one scatter routine (132 -> 81 words); the image's last 38 words (twins tail, walk enter/return block, twins words 0..20) move into the freed words at 0x3888, the twins check's three far branches through jumps at 0x3920; signer 21996 -> 21844 bytes; ours): `wbWords`: the grid's `back` jump (to the walk entry at 0x3894) re-encoded.
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, R-w2+: image-end block moved into code holes as jal hops): `wbWords`' 7 nops (0x2914) hold twins words 81..86 and `j 0x1ec0`.
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, S-Wb: the signer's walk words freed by S-Wa are cashed: the grid block, Lz.bT and Lz.rtCode move into the hole at 0x27dc, the twins slide down, the image end moves down 312 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Wa: the signer's plain and absorbing walks merged behind one gate word; ours, after the key generator's v7)
-- Modified 2026-12-19 (Yukon, S-La: the signer's leaf chain calls rolled into one loop; ours)
-- Modified 2026-12-16 by PiHiker. Share the ordinary and recorded fold programs.
import ShrincsGolfCandidate.Match.Machine.FoldRun

/-! # Shared chain headers for ordinary and recorded leaves

The caller's x8 points at one of five three-instruction dispatch blocks.
The first jump enters the one chain loop at 0x2a20 (Yukon S-La). The next two
select the plain and absorbing walk routines. The loop preserves the
outer return in x1. Each walk's link in x4 points back into the loop.
-/
namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Survive.Fold91
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

namespace Trace.Compact

open SFit (activeBase activeCount bitmap cacheEnd points)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
variable {image : Image} {base : Word} {l : Fin 4} {c tree lf src dst i j n : Nat}
    {s t u : MachineState} {x : S54F.Sends} {v : S54F.Table}

def saved (l : Fin 4) : Word :=
  if l.val = 3 then 0x2a14 else if l.val = 1 then 0x2954 else 0x2948
def ordinary (l : Fin 4) : Word :=
  if l.val = 1 then 0x293c else 0x2930
def anchor (l : Fin 4) (trace : Bool) := if trace then saved l else ordinary l
def core (_ : Fin 4) : Word := 0x2a20

/-- Yukon P4b / S-FOLD-BANK: all three fold walks share one 23-word step subroutine at 0x26fc;
ordinary loop at 0x2758 (ret at 0x2760), traced loop0 at 0x2764, top loop3 at 0x2780. -/
def target (l : Fin 4) : Word := if isTop l then 0x2780 else 0x2764
def walkPC (l : Fin 4) (trace : Bool) : Word := if trace then target l else 0x2758

def wGateWord : BitVec 32 := 0x00088a63#32
def ptrCode30 : List (BitVec 32) := [0xffc88893#32, 0xff853f03#32, 0x01e36333#32]
def wStepBack : List (BitVec 32) := (backCode true).take 11 ++ [0x00038067#32]
def wStepCode : List (BitVec 32) :=
  hiCode ++ [wGateWord] ++ (0x0008d503#32 :: ptrCode30) ++ storeCode ++ [0x00000073#32] ++ wStepBack
def ordLoop : List (BitVec 32) := [0xfa5ff3ef#32, 0xfe081ee3#32, 0x00020067#32]
def loop0Tail : List (BitVec 32) := [0xfe0806e3#32, 0xf85ff3ef#32, 0xfe9ff06f#32]
def loop3Tail : List (BitVec 32) := [0xfa080ae3#32, 0xf4dff3ef#32, 0xfcdff06f#32]
def loop0 : List (BitVec 32) := wideCode ++ loop0Tail
def loop3 : List (BitVec 32) := (packCode ++ emitCode) ++ loop3Tail
def traceLoop (l : Fin 4) : List (BitVec 32) := if isTop l then loop3 else loop0
def ownerHoleA1 : List (BitVec 32) := [
  0xfe013903#32, 0xfd813983#32, 0xfd013a03#32, 0xfc813a83#32, 0xfc013b03#32, 0xfb813b83#32, 0xfb013c03#32, 0xfa813c83#32,
  0xae0ff06f#32]
def ownerHoleA2 : List (BitVec 32) := [
  0x0a080863#32, 0x00050e13#32, 0x00058e93#32, 0x00060f13#32, 0x00001537#32, 0x00e53423#32, 0x02053023#32, 0x02053423#32,
  0x02053823#32, 0x02053c23#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x08700713#32, 0x00079663#32,
  0x00088463#32, 0x08f00713#32, 0x02179313#32, 0x0066e6b3#32, 0x00100893#32, 0x02189893#32, 0x028f1393#32, 0x0076e333#32,
  0x00653023#32, 0x01c53823#32, 0x01d53c23#32, 0x00000073#32, 0x00063e03#32, 0x00863e83#32, 0x01063f83#32, 0x02efffb3#32,
  0x08700713#32, 0x007e9e93#32, 0x007ede93#32, 0x039f9393#32, 0x007eeeb3#32, 0x007fdf13#32, 0x011686b3#32, 0xfff80813#32,
  0xfa081ce3#32, 0x000e0513#32, 0x000e8593#32, 0x000f0613#32, 0x00008067#32, 0x00000013#32]
def nopWord : BitVec 32 := 0x00000013#32

/-- Yukon S-La: the 71 words of the rolled chain loop at 0x2a20 (the `jalr x0,0(x1)` after them is the leaf return).
Word 0 sets `x13 = 0`; the loop head is word 1 (0x2a24). -/
def loopWords : List (BitVec 32) :=
  [0x00000693,0x00447393,0x00369313,0x00469813,0x01030333,0x006a8333,0x00033e03,0x00833e83,
   0x01033f03,0x000d0513,0x02038063,0x02a00813,0xff468893,0x0026b313,0x00030463,0x00845813,
   0x0ac00313,0x0240006f,0x03500813,0xff568893,0x0016b313,0x032c1393,0x0003c463,0x00c6b313,
   0x40680833,0x0d800313,0x02688333,0x017308b3,0xffc88893,0x01c69693,0x0186e6b3,0x00604463,
   0x00000893,0x00440267,0x01c6d693,0x01f6f693,0x00447393,0x0023d393,0x40768833,0x01200313,
   0x06685063,0x00d6b313,0x00134313,0x00737333,0x00668833,0x02400313,0x02680333,0x01630333,
   0x00187813,0x00081c63,0x03c33423,0x03d33823,0x029f1f13,0x01e33023,0x01c0006f,0x01c33a23,
   0x01d33e23,0x02af1f13,0xfdc33383,0x007f6f33,0xfde33e23,0x00168693,0xf0dff06f,0x00000013,
   0x00381313,0x00481393,0x00730333,0x00930333,0xe5c33823,0xe5d33c23,0xe7e33023,0x00168693,
   0x01400313,0xee6810e3]

def leafCode (_ : Fin 4) : List (BitVec 32) := loopWords

def jump (rd : Nat) (a : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (0x6f + 128*rd + (a/2%1024)*2^21 + (a/2048%2)*2^20 +
    (a/4096%256)*2^12 + (a/1048576%2)*2^31)

def GoodMode (l : Fin 4) (trace : Bool) := trace = true ∨ l.val < 3
instance (l : Fin 4) (tr : Bool) : Decidable (GoodMode l tr) := by unfold GoodMode; infer_instance

theorem go {im : Image} {a : MachineState} {imm : BitVec 21}
    (hf : fetch im a = some (.base (.JAL .x4 imm))) :
    Steps im a 1 1 ((a.setReg .x4 (a.pc + 4#64)).setPC (a.pc + signExtend21 imm)) := by
  have hs : ordinaryStep a (.base (.JAL .x4 imm)) =
      some ((a.setReg .x4 (a.pc + 4#64)).setPC (a.pc + signExtend21 imm)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

def goWord (a b : Word) := jump 0 ((b-a).toNat%2^21)
def jumpAt (im : Image) (a b : Word) : Prop := CodeAt im a [goWord a b]

def north (b : Word) (p : Bool) : Word := b + (if p then 4 else 8)

def headerBlock (l : Fin 4) (tr : Bool) :=
  let a := anchor l tr
  [goWord a (core l), goWord (a+4) (walkPC l tr)]

def ret : List (BitVec 32) := [0x00020067#32]

/-- Yukon S-Wb: the 85 words at 0x27dc that S-Wa freed hold the grid block (53 words, from 0x5f78), `Lz.bT`
(5) and `Lz.rtCode` (20, both from the image end), then 7 nops.  Generated from the expected image by
mk_swb.py. -/
def wbChains : List (BitVec 32) := [
  0x00002537#32, 0x5e050513#32, 0x000285b7#32, 0x00001637#32, 0x26060613#32, 0x00000693#32, 0x01500713#32, 0x03600793#32,
  0x00c00813#32, 0x778000ef#32, 0x0001a2b7#32, 0x0482b603#32, 0x00860613#32, 0x00000693#32, 0x01600713#32, 0x02b00793#32,
  0x00200813#32, 0x758000ef#32, 0x0001a2b7#32, 0x0502b603#32, 0x00860613#32, 0x00000693#32, 0x01500713#32, 0x03600793#32,
  0x00100813#32, 0x738000ef#32, 0x000012b7#32, 0x1002b583#32, 0x3b200293#32, 0x025585b3#32, 0x0001a2b7#32, 0x0582b603#32,
  0x00860613#32, 0x00000693#32, 0x01600713#32, 0x001007b7#32, 0x006f2837#32, 0x78080813#32, 0x00063283#32, 0x02a00313#32,
  0x0062b3b3#32, 0x407003b3#32, 0x40530333#32, 0x00737333#32, 0x00658333#32, 0x00431393#32, 0x007783b3#32, 0x00635293#32,
  0x00329293#32, 0x005802b3#32, 0x0003be03#32, 0x0083be83#32, 0x0002bf03#32, 0x006f5f33#32, 0x001f7f13#32, 0x01c53023#32,
  0x01d53423#32, 0x01e53823#32, 0x02b58593#32, 0x02050513#32, 0x00860613#32, 0x00168693#32, 0xfae6e0e3#32, 0x2740006f#32]
def wbPaths : List (BitVec 32) := [
  0x00591293#32, 0x005482b3#32, 0x0182b303#32, 0x006a3023#32, 0x008a0a13#32, 0x00194293#32, 0x00529293#32, 0x005482b3#32,
  0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x000022b7#32, 0xb4028293#32, 0x000280e7#32, 0x00a43023#32, 0x00b43423#32,
  0x01040413#32, 0x00195913#32, 0x00100393#32, 0x3610206f#32]
def wbWords : List (BitVec 32) := wbChains ++ (wbPaths ++ [0x00000013#32])
theorem wbChains_len : wbChains.length = 64 := rfl
theorem wbPaths_len : wbPaths.length = 20 := rfl
theorem wbWords_len : wbWords.length = 85 := rfl

def bank :=
  wStepCode ++ (ordLoop ++ (loop0 ++ (loop3 ++ (ownerHoleA1 ++ (wbWords ++
  (headerBlock 0 false ++ ([nopWord] ++ (headerBlock 1 false ++ ([nopWord] ++
  (headerBlock 0 true ++ ([nopWord] ++ (headerBlock 1 true ++
  (ownerHoleA2 ++ (headerBlock 3 true ++ [nopWord]))))))))))))))

theorem bank_len : bank.length = 201 := by decide +kernel

structure Sites (im : Image) : Prop where
  stepBody : CodeAt im 0x26fc wStepCode
  ordBody : CodeAt im 0x2758 ordLoop
  traceBody : ∀ l : Fin 4, CodeAt im (target l) (traceLoop l)
  entry : ∀ l tr, GoodMode l tr → CodeAt im (anchor l tr) (headerBlock l tr)

theorem sites (code : CodeAt image 0x26fc bank) : Sites image := by
  obtain ⟨st,q⟩ := split_code code
  obtain ⟨ol,q⟩ := split_code q
  obtain ⟨l0,q⟩ := split_code q
  obtain ⟨l3,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨o0,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨o1,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨s0,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨s1,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨s3,_⟩ := split_code q
  refine ⟨st,ol,fun l => ?_,fun l tr h => ?_⟩
  · fin_cases l
    · exact l0
    · exact l0
    · exact l0
    · exact l3
  · cases tr
    · fin_cases l
      · exact o0
      · exact o1
      · exact o0
      · rcases h with h|h <;> [contradiction; (simp at h)]
    · fin_cases l
      · exact s0
      · exact s1
      · exact s0
      · exact s3

theorem wb_at (code : CodeAt image 0x26fc bank) : CodeAt image 0x27dc wbWords := by
  obtain ⟨_,q⟩ := split_code code
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨wb,_⟩ := split_code q
  exact wb

theorem ownerHoleA1_at (code : CodeAt image 0x26fc bank) : CodeAt image 0x27b8 ownerHoleA1 := by
  obtain ⟨_,q⟩ := split_code code
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨a1,_⟩ := split_code q
  exact a1

theorem ownerHoleA2_at (code : CodeAt image 0x26fc bank) : CodeAt image 0x295c ownerHoleA2 := by
  obtain ⟨_,q⟩ := split_code code
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨a2,_⟩ := split_code q
  exact a2

variable {l : Fin 4} {tr : Bool}
def JumpOK (a b : Word) :=
  let imm := BitVec.ofNat 21 ((b-a).toNat%2^21)
  (match decodeInstruction (goWord a b) with
    | some (.base (.JAL .x0 v)) => v == imm
    | _ => false) = true ∧ a + signExtend21 imm = b
instance (a b : Word) : Decidable (JumpOK a b) := by unfold JumpOK; infer_instance

theorem jump_run {a b : Word} (ok : JumpOK a b) (code : jumpAt image a b)
    (hp : s.pc = a) : Steps image s 1 1 (s.setPC b) := by
  let imm := BitVec.ofNat 21 ((b-a).toNat%2^21)
  have dec : decodeInstruction (goWord a b) = some (.base (.JAL .x0 imm)) := by
    have h := ok.1
    split at h
    · unfold imm; rw [← beq_iff_eq.mp h]; assumption
    · contradiction
  have step : ordinaryStep s (.base (.JAL .x0 imm)) = some (s.setPC b) := by
    have ho : a + signExtend21 imm = b := ok.2
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp,ho]
  exact Steps.step ((CodeAt.fetch_at code 0 _ rfl s (by simpa using hp)).trans dec) step (Steps.refl _)

theorem enter_mode (mode : GoodMode l tr) (sites : Sites image)
    (hp : s.pc = anchor l tr) : Steps image s 1 1 (s.setPC (core l)) := by
  have all : ∀ (i : Fin 4) (b : Bool), JumpOK (anchor i b) (core i) := by decide +kernel
  have code := CodeAt.sub (sites.entry l tr mode) 0 1 (by simp [headerBlock])
  rw [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at code
  exact jump_run (all l tr) code hp

theorem index_sum (c : Nat) (hc : c < 22) : (W c <<< 3)+(W c <<< 4) = W (24*c) := by
  have all : ∀ i : Fin 22, (W i.val <<< 3)+(W i.val <<< 4) = W (24*i.val) := by decide +kernel
  exact all ⟨c,hc⟩

end Trace.Compact
end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine

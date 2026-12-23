-- Modified 2026-12-22 (Yukon, P6c: shared Starts/PRF/desc/packet/strip/pack/memcpy routines; prepareCode[182..271] relocated into freed holes; ours)
-- Modified 2026-12-22 (Yukon, P6a / S-MERKLE-HASH + S-ROUTE-WALK-CHILD + S-C18-WALK-POST + S-MOD91: shared Merkle hash, child-pair calc, C18/Select batchBuild hoist, caller prep, and mod91; prepareCode tail relocated into freed holes; ours): `ownerHoleA2[44]` retargeted to `ownerHoleB1` at `0x2344`.
-- Modified 2026-12-21 (Yukon, P5f / S-ROW-STAGE harvest: Row.body 110w holes filled with remaining ownerCode and prepareCode tail; ours): `ownerHoleA2[44]` (0x2a0c) retargeted to `ownerHoleB1` at `0x4b7c` (`0x1700206f#32`).
-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours): `ownerHoleA2[33]` (0x29e0) retargeted to `bCLIMB` at `0x3400` (`0x2210006f#32`).
-- Modified 2026-12-21 (Yukon, P4b / S-FOLD-BANK + S-PREP-C1-ADD: shared Compact.bank walk loops and RvsPrepare bRLBody calling CODE_hout_node_c1; ownerCode tail relocated into freed holes; ours): `wStepCode` (23w at 0x26fc using x30 in `ptrCode30` and returning via `jalr x0, 0(x7)`), `ordLoop` (3w at 0x2758 with shared `ret` at 0x2760), `loop0` (7w at 0x2764), and `loop3` (14w at 0x2780) free 9w at 0x27b8 (`ownerHoleA1`) and 46w at 0x295c (`ownerHoleA2`) inside `Compact.bank` (201w unchanged).
-- Modified 2026-12-21 (Yukon, P2a / S4a: shared sparse-tree layer driver front and scatter; twins tail, walk block and twins[0..19] moved to 0x3888; idea: RKursatV, submission 89350212): `wbWords` jump at 0x28ac re-encoded to 0x3894.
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

/-- Yukon P4b / S-FOLD-BANK (ours): all three fold walks share one 23-word step subroutine at 0x26fc;
ordinary loop at 0x2758 (ret at 0x2760), traced loop0 at 0x2764, top loop3 at 0x2780. -/
def target (l : Fin 4) : Word := if isTop l then 0x2780 else 0x2764
def walkPC (l : Fin 4) (trace : Bool) : Word := if trace then target l else 0x2758

/-- Yukon S-Wa + P4b / S-FOLD-BANK (ours): `ptrCode30` uses dead `x30` instead of `x7` so `x7` serves as the
subroutine link register for `wStepCode`. -/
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
  0x000d0813#32, 0x6e8000ef#32, 0x1f80006f#32, 0x5182b903#32, 0x18030a63#32, 0x18038863#32,
  0x0005c937#32, 0x20090913#32, 0x1840006f#32]
def ownerHoleA2 : List (BitVec 32) := [
  0x0004b503#32, 0x0084b583#32, 0x0104b603#32, 0xfffb0293#32, 0x00567633#32, 0x01099313#32,
  0x006b86b3#32, 0x00040713#32, 0x00000793#32, 0x000b0893#32, 0xe3899ae3#32, 0x41bd0833#32,
  0x518000ef#32, 0x00acb023#32, 0x00bcb423#32, 0x00ccb823#32, 0x01099313#32, 0x006b86b3#32,
  0x00040713#32, 0x41bd07b3#32, 0x000d8813#32, 0x000b0893#32, 0x4f0000ef#32, 0x00a93023#32,
  0x00b93423#32, 0x00c93823#32, 0x015484b3#32, 0x02090913#32, 0x00198993#32, 0xf94996e3#32,
  0x2000e2b7#32, 0x30028293#32, 0x005b9463#32, 0x2210006f#32, 0x000042b7#32, 0x5302b303#32,
  0x5002b383#32, 0x02030063#32, 0x00038e63#32, 0x0005c4b7#32, 0x20048493#32, 0x20048913#32,
  0x00000993#32, 0x001a5a13#32, 0x939ff06f#32, 0x30c0206f#32]
def nopWord : BitVec 32 := 0x00000013#32

/-- Yukon S-La: the 71 words of the rolled chain loop at 0x2a20 (the `jalr x0,0(x1)` after them is the leaf return).
Word 0 sets `x13 = 0`; the loop head is word 1 (0x2a24). -/
def loopWords : List (BitVec 32) :=
  [0x00000693,0x00447393,0x00369313,0x00469813,0x01030333,0x006a8333,0x00033e03,0x00833e83,
   0x01033f03,0x000d0513,0x02038063,0x02a00813,0xff468893,0x0026b313,0x00030463,0x00845813,
   0x0ac00313,0x0180006f,0x03500813,0xff568893,0x0016b313,0x40680833,0x0d800313,0x02688333,
   0x017308b3,0xffc88893,0x01c69693,0x0186e6b3,0x00604463,0x00000893,0x00440267,0x01c6d693,
   0x01f6f693,0x00447393,0x0023d393,0x40768833,0x01200313,0x06685063,0x00d6b313,0x00134313,
   0x00737333,0x00668833,0x02400313,0x02680333,0x01630333,0x00187813,0x00081c63,0x03c33423,
   0x03d33823,0x029f1f13,0x01e33023,0x01c0006f,0x01c33a23,0x01d33e23,0x02af1f13,0xfdc33383,
   0x007f6f33,0xfde33e23,0x00168693,0xf19ff06f,0x00000013,0x00381313,0x00481393,0x00730333,
   0x00930333,0xe5c33823,0xe5d33c23,0xe7e33023,0x00168693,0x01400313,0xee6816e3]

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

/-- Yukon S-Wb + P6c: the 85 words at 0x27dc hold the shortened grid block (39w: 0x27dc..0x2878),
`stripFillSub` (13w @ 0x2878..0x28ac) + 1 NOP, `Lz.bT` (5w @ 0x28b0..0x28c4, word 4 -> 0x42bc),
`Lz.rtCode` (20w), and twins tail (7w). -/
def stripFillSub : List (BitVec 32) :=
  [0x00053283#32,0x00853e03#32,0xfe050513#32,0x0132d293#32,0x02ce7e33#32,0x02de0e33#32,
   0x01c282b3#32,0x02c2f2b3#32,0x02e2d2b3#32,0x00533023#32,0x00830313#32,0xfe731ce3#32,
   0x00008067#32]

def wbWords : List (BitVec 32) :=
  [0x000012b7,0x1182b203,0xffc20313,0x00135393,0x00639393,0x00931313,0x00ff31b7,0x5b018193,
   0x006181b3,0x007181b3,0x00420213,0x00100293,0x000404b7,0x04048493,0x0001b683,0x0081b983,
   0x02099993,0x013686b3,0x0101b703,0x0181b983,0x02099993,0x01370733,0x0201b903,0x0281b983,
   0x02099993,0x01390933,0x0301b883,0x0381ba03,0x00000793,0xfff20813,0x00000993,0x7d5000ef,
   0xfa021ce3,0x009e0337,0x00a403b7,0x00033023,0x00830313,0xfe731ce3,0x0200106f,0x00053283,
   0x00853e03,0xfe050513,0x0132d293,0x02ce7e33,0x02de0e33,0x01c282b3,0x02c2f2b3,0x02e2d2b3,
   0x00533023,0x00830313,0xfe731ce3,0x00008067,0x00000013,0x0002b683,0x02069693,0x0206d693,
   0xfed2b823,0x1fd0106f,0x09050693,0x02200e93,0xffe00293,0x00054303,0x00150513,0x01e37393,
   0x00d383b3,0x0003d383,0x00c39393,0x00535313,0x00530333,0x01a3131b,0x00736333,0x0065b023,
   0x00858593,0x00128293,0xfdd296e3,0x00858593,0xfcc590e3,0x00010067,0x00131e13,0x006e0e33,
   0x003e1e13,0x015e0e33,0x010e6783,0x0107d813,0xd94ff06f]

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

  constructor
  · exact st
  · exact ol
  · intro l
    unfold target traceLoop
    cases isTop l
    exacts [l0,l3]
  · intro l tr mode
    cases tr
    · fin_cases l
      · exact o0
      · exact o1
      · exact o0
      · exact False.elim ((by decide : ¬ GoodMode 3 false) mode)
    · fin_cases l; exacts [s0,s1,s0,s3]

/-- Yukon S-Wb: the cashed words, bank words 56..140. -/
theorem wb_at (code : CodeAt image 0x26fc bank) : CodeAt image 0x27dc wbWords := by
  obtain ⟨_,q⟩ := split_code code
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨wb,_⟩ := split_code q
  exact wb

/-- Yukon P4b / S-FOLD-BANK (ours): relocated ownerCode slice A1 at 0x27b8..0x27dc (9w). -/
theorem ownerA1_at (code : CodeAt image 0x26fc bank) : CodeAt image 0x27b8 ownerHoleA1 := by
  obtain ⟨_,q⟩ := split_code code
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨_,q⟩ := split_code q
  obtain ⟨a1,_⟩ := split_code q
  exact a1

/-- Yukon P4b / S-FOLD-BANK (ours): relocated ownerCode slice A2 at 0x295c..0x2a14 (46w). -/
theorem ownerA2_at (code : CodeAt image 0x26fc bank) : CodeAt image 0x295c ownerHoleA2 := by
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

variable {tr : Bool} {tab : Nat}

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

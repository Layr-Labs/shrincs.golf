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

def target (l : Fin 4) (c : Nat) : Word :=
  if isTop l then (if plainAt l c then 0x288c else 0x2960)
  else (if plainAt l c then 0x27a4 else 0x2810)
def plainTarget (l : Fin 4) (c : Nat) : Word :=
  if plainAt l c then 0x26fc else 0x2748
def walkPC (l : Fin 4) (c : Nat) (trace : Bool) :=
  if trace then target l c else plainTarget l c


/-- Yukon S-La: the 71 words of the rolled chain loop at 0x2a20 (the `jalr x0,0(x1)` after them is the leaf return).
Word 0 sets `x13 = 0`; the loop head is word 1 (0x2a24). -/
def loopWords : List (BitVec 32) :=
  [0x00000693,0x00447393,0x00369313,0x00469813,0x01030333,0x006a8333,0x00033e03,0x00833e83,
   0x01033f03,0x000d0513,0x02038063,0x02a00813,0xff468893,0x0026b313,0x00030463,0x00845813,
   0x0ac00313,0x0180006f,0x03500813,0xff568893,0x0016b313,0x40680833,0x0d800313,0x02688333,
   0x017308b3,0xffc88893,0x01c69693,0x0186e6b3,0x00604663,0x00440267,0x0080006f,0x00840267,
   0x01c6d693,0x01f6f693,0x00447393,0x0023d393,0x40768833,0x01200313,0x04685e63,0x00d6b313,
   0x00134313,0x00737333,0x00668833,0x02400313,0x02680333,0x01630333,0x00187813,0x00081c63,
   0x03c33423,0x03d33823,0x029f1f13,0x01e33023,0x01c0006f,0x01c33a23,0x01d33e23,0x02af1f13,
   0xfdc33383,0x007f6f33,0xfde33e23,0x00168693,0xf15ff06f,0x00381313,0x00481393,0x00730333,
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
  [goWord a (core l), goWord (a+4) (walkPC l 0 tr), goWord (a+8) (walkPC l 13 tr)]

def ret : List (BitVec 32) := [0x00020067#32]

def bank :=
  (loopCode true ++ ret) ++ ((loopCode false ++ ret) ++
  ((loop 0 0 ++ ret) ++ ((loop 0 12 ++ ret) ++ ((loop 3 0 ++ ret) ++
  (headerBlock 0 false ++ (headerBlock 1 false ++
  (headerBlock 0 true ++ (headerBlock 1 true ++
  ((loop 3 13 ++ ret) ++ headerBlock 3 true)))))))))

theorem bank_len : bank.length = 201 := by decide +kernel

structure Sites (im : Image) : Prop where
  ordinaryBody : ∀ p : Bool, CodeAt im (if p then 0x26fc else 0x2748) (loopCode p ++ ret)
  traceBody : ∀ (l : Fin 4) (c : Nat), CodeAt im (target l c) (loop l c ++ ret)
  entry : ∀ l tr, GoodMode l tr → CodeAt im (anchor l tr) (headerBlock l tr)

theorem sites (code : CodeAt image 0x26fc bank) : Sites image := by
  obtain ⟨op,q⟩ := split_code code
  obtain ⟨oa,q⟩ := split_code q
  obtain ⟨tp,q⟩ := split_code q
  obtain ⟨ta,q⟩ := split_code q
  obtain ⟨up,q⟩ := split_code q
  obtain ⟨o0,q⟩ := split_code q
  obtain ⟨o1,q⟩ := split_code q
  obtain ⟨s0,q⟩ := split_code q
  obtain ⟨s1,q⟩ := split_code q
  obtain ⟨ua,s3⟩ := split_code q

  constructor
  · intro p; cases p; exact oa; exact op
  · intro l c
    unfold target loop putCode
    cases isTop l <;> cases plainAt l c
    exacts [ta,tp,ua,up]
  · intro l tr mode
    cases tr
    · fin_cases l
      · exact o0
      · exact o1
      · exact o0
      · exact False.elim ((by decide : ¬ GoodMode 3 false) mode)
    · fin_cases l; exacts [s0,s1,s0,s3]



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

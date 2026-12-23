-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
-- Modified 2026-12-16 by PiHiker. Share the ordinary and recorded fold programs.
import ShrincsGolfCandidate.Match.Machine.FoldRun
set_option debug.skipKernelTC true

/-! # Shared chain headers for ordinary and recorded leaves

The caller's x8 points at one of five three-instruction dispatch blocks.
The first jump selects the list of chain calls, even or odd. The next two
select the plain and absorbing walk routines. Each call preserves the
outer return in x1. Its own link in x4 points at the chain-end stores.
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
def core (l : Fin 4) : Word := if l.val % 2 = 0 then 0x2b38 else 0x2d94

def target (l : Fin 4) (c : Nat) : Word :=
  if isTop l then (if plainAt l c then 0x288c else 0x2960)
  else (if plainAt l c then 0x27a4 else 0x2810)
def plainTarget (l : Fin 4) (c : Nat) : Word :=
  if plainAt l c then 0x26fc else 0x2748
def walkPC (l : Fin 4) (c : Nat) (trace : Bool) :=
  if trace then target l c else plainTarget l c

inductive Header where
  | p52 | p53 | short | p42 | a53 | a42
  deriving DecidableEq

def which (l : Fin 4) (c : Nat) : Header :=
  if l.val%2 = 0 then
    if c < 12 then (if c = 0 then .p52 else .p53) else .a53
  else if c < 13 then (if c < 2 then .short else .p42) else .a42

def Header.pc : Header → Word
  | .p52 => 0x2a20
  | .p53 => 0x2a48
  | .short => 0x2a80
  | .p42 => 0x2ab0
  | .a53 => 0x2ae0
  | .a42 => 0x2b0c

def Header.plain : Header → Bool
  | .a53 | .a42 => false
  | _ => true

def layerBit (h : Word) : Word := (h >>> 13) &&& 1#64

def Header.count : Header → Word → Word → Word
  | .p52, _, _ => 52
  | .p53, _, bit => bit + 52
  | .a53, _, _ => 53
  | .p42, _, _ | .a42, _, _ => 42
  | .short, a, _ => a >>> 8

theorem layerBit_eq (l : Fin 4) (lf : Nat) :
    layerBit ((W l.val <<< 12) ||| (W lf <<< 16)) = layerBit (W l.val <<< 12) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [layerBit,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or]
  by_cases z : i = 0
  · subst i
    simp [BitVec.getLsbD_shiftLeft]
  · have off : (1#64).getLsbD i = false := by
      have all : ∀ k : Fin 64, k.val ≠ 0 → (1#64).getLsbD k.val = false := by decide +kernel
      exact all ⟨i,hi⟩ z
    simp only [off,Bool.and_false]

/-- The first two odd chains use the high part of the dispatch address.
For layer one this is 41 for either variant, and for layer three it is 42. -/
def Header.nWord : Header → BitVec 32
  | .p52 => 0x03400813
  | .p53 | .a53 => 0x03500813
  | .p42 | .a42 => 0x02a00813
  | .short => 0x00845813

/-- At c=0 the source pointer already addresses the first cell.
The two saved instructions let the shared even header read bit 13 of x24. -/
def Header.arith (d : Header) : List (BitVec 32) :=
  match d with
  | .p52 => [0x00369313,0x006a8333,0x03400813,0x000d0513]
  | .p53 => [0x00369313,0x00469393,0x00730333,0x006a8333,0x00dc5813,0x00187813,0x03480813,0x000d0513]
  | _ => [0x00369313,0x00469393,0x00730333,0x006a8333,d.nWord] ++
    (if d.plain then [0x000d0513] else [])

def Header.extra : Header → Nat
  | .p52 => 6
  | .p53 => 10
  | _ => 8

def fetchStart : List (BitVec 32) :=
  [0x00033e03,0x00833e83,0x01033f03,0x01c69693,0x0186e6b3]

def dispatch (p : Bool) : BitVec 32 := if p then 0x00440067 else 0x00840067
def Header.words (d : Header) := d.arith ++ (fetchStart ++ [dispatch d.plain])

def operands (l : Fin 4) (c : Nat) : List (BitVec 32) :=
  [insI 0x693 c] ++ if plainAt l c then [] else
    [insI 0xb8893 (tabOffset l (c-(row91 l).plain) ((row91 l).top c))]

def countOps (l : Fin 4) (c : Nat) := if plainAt l c then 1 else 2

def skip (l : Fin 4) : Nat → Nat
  | 0 => 0
  | c+1 => skip l c + (countOps l c + 1 + (endCode (row91 l) c).length)

def site (l : Fin 4) (c : Nat) := core l + W (4 * skip l c) + W (4*countOps l c)
def delta (l : Fin 4) (c : Nat) := ((which l c).pc - site l c).toNat % 2^21

def jump (rd : Nat) (a : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (0x6f + 128*rd + (a/2%1024)*2^21 + (a/2048%2)*2^20 +
    (a/4096%256)*2^12 + (a/1048576%2)*2^31)
def callWord (l : Fin 4) (c : Nat) := jump 4 (delta l c)
def chainCode (l : Fin 4) (c : Nat) := operands l c ++ ([callWord l c] ++ endCode (row91 l) c)
def prefixCode (l : Fin 4) : Nat → List (BitVec 32)
  | 0 => []
  | c+1 => prefixCode l c ++ chainCode l c
def leafCode (l : Fin 4) := prefixCode l (row91 l).size

theorem ops_len (l : Fin 4) (c : Nat) : (operands l c).length = countOps l c := by
  unfold operands countOps; cases plainAt l c <;> rfl

theorem length_eq (l : Fin 4) (c : Nat) : (prefixCode l c).length = skip l c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [prefixCode,chainCode,List.length_append,ih,skip,ops_len,List.length_cons,List.length_nil]
    omega

theorem site_eq (l : Fin 4) (c : Nat) :
    next (next (core l) (prefixCode l c)) (operands l c) = site l c := by
  rw [next,next,length_eq,ops_len]; rfl

def GoodMode (l : Fin 4) (trace : Bool) := trace = true ∨ l.val < 3
instance (l : Fin 4) (tr : Bool) : Decidable (GoodMode l tr) := by unfold GoodMode; infer_instance

def isCall (w : BitVec 32) (a : BitVec 21) : Bool :=
  match decodeInstruction w with
  | some (.base (.JAL .x4 offset)) => offset == a
  | _ => false
theorem isCall_eq (w : BitVec 32) (a : BitVec 21) (h : isCall w a = true) :
    decodeInstruction w = some (.base (.JAL .x4 a)) := by
  unfold isCall at h
  split at h
  · rw [← beq_iff_eq.mp h]; assumption
  · contradiction

def CallOK (l : Fin 4) (c : Nat) : Prop :=
  isCall (callWord l c) (BitVec.ofNat 21 (delta l c)) = true ∧
  site l c + signExtend21 (BitVec.ofNat 21 (delta l c)) = (which l c).pc ∧
  (site l c + 4#64) &&& ~~~1#64 = site l c + 4#64
instance (l : Fin 4) (c : Nat) : Decidable (CallOK l c) := by unfold CallOK; infer_instance

theorem checked (l : Fin 4) (c : Nat) (hc : c < (row91 l).size) : CallOK l c := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have all : ∀ (a : Fin 4) (b : Fin 22), CallOK a b.val := by decide +kernel
  exact all l ⟨c,cl⟩

theorem go {im : Image} {a : MachineState} {imm : BitVec 21}
    (hf : fetch im a = some (.base (.JAL .x4 imm))) :
    Steps im a 1 1 ((a.setReg .x4 (a.pc + 4#64)).setPC (a.pc + signExtend21 imm)) := by
  have hs : ordinaryStep a (.base (.JAL .x4 imm)) =
      some ((a.setReg .x4 (a.pc + 4#64)).setPC (a.pc + signExtend21 imm)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)


def PlanOK (l : Fin 4) (c : Nat) :=
  (which l c).plain = plainAt l c ∧
  ∀ tr : Bool, GoodMode l tr →
    (which l c).count (anchor l tr) (layerBit (W l.val <<< 12)) = W ((row91 l).top c)

instance (l : Fin 4) (c : Nat) : Decidable (PlanOK l c) := by unfold PlanOK; infer_instance
theorem plan (l : Fin 4) (c : Nat) (hc : c < (row91 l).size) : PlanOK l c := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have all : ∀ (a : Fin 4) (b : Fin 22), PlanOK a b.val := by decide +kernel
  exact all l ⟨c,cl⟩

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
  ((loop 3 13 ++ ret) ++ (headerBlock 3 true ++
  (Header.p52.words ++ (Header.p53.words ++ (Header.short.words ++
  (Header.p42.words ++ (Header.a53.words ++ Header.a42.words)))))))))))))))

theorem bank_len : bank.length = 271 := by decide +kernel

structure Sites (im : Image) : Prop where
  ordinaryBody : ∀ p : Bool, CodeAt im (if p then 0x26fc else 0x2748) (loopCode p ++ ret)
  traceBody : ∀ (l : Fin 4) (c : Nat), CodeAt im (target l c) (loop l c ++ ret)
  headers : ∀ d : Header, CodeAt im d.pc d.words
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
  obtain ⟨ua,q⟩ := split_code q
  obtain ⟨s3,q⟩ := split_code q
  obtain ⟨h0,q⟩ := split_code q
  obtain ⟨h1,q⟩ := split_code q
  obtain ⟨h2,q⟩ := split_code q
  obtain ⟨h3,q⟩ := split_code q
  obtain ⟨h4,h5⟩ := split_code q

  constructor
  · intro p; cases p; exact oa; exact op
  · intro l c
    unfold target loop putCode
    cases isTop l <;> cases plainAt l c
    exacts [ta,tp,ua,up]
  · intro d; cases d; exacts [h0,h1,h2,h3,h4,h5]
  · intro l tr mode
    cases tr
    · fin_cases l
      · exact o0
      · exact o1
      · exact o0
      · exact False.elim ((by decide : ¬ GoodMode 3 false) mode)
    · fin_cases l; exacts [s0,s1,s0,s3]


variable {tr : Bool} {tab : Nat}

def OpsOK (l : Fin 4) (c : Nat) :=
  let d := countOps l c
  let x := (RegFile.init.set .x13 (.c (W c)))
  let x := if plainAt l c then x else x.set .x17
    (addC (.reg .x23) (W (tabOffset l (c-(row91 l).plain) ((row91 l).top c))))
  symRun {} (operands l c) 0x1000#64 d =
    some ⟨⟨x,[],[]⟩,.c (0x1000 + W (4*d)),.fuel,d,d⟩ ∧
    allPcIndep (operands l c) = true
private theorem ops_even (c : Nat) (hc : c < 21) : OpsOK 0 c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩
private theorem ops_odd (c : Nat) (hc : c < 22) : OpsOK 1 c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩
theorem ops_ok (l : Fin 4) (c : Nat) (hc : c < (row91 l).size) : OpsOK l c := by
  fin_cases l
  · exact ops_even c hc
  · exact ops_odd c hc
  · change c < 21 at hc
    interval_cases c <;> exact ⟨rfl,rfl⟩
  · change c < 22 at hc
    interval_cases c <;> exact ⟨rfl,rfl⟩

theorem ops_run (hc : c < (row91 l).size)
    (code : CodeAt image base (operands l c)) (pc : s.pc = base)
    (ht : s.getReg .x23 = W tab) :
    ∃ t, Steps image s (countOps l c) (countOps l c) t ∧
      t.pc = next base (operands l c) ∧ t.getReg .x13 = W c ∧
      (plainAt l c = false → t.getReg .x17 = pointerBase tab l c ((row91 l).top c)) ∧
      RegsPreserved [.x13,.x17] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨sym,ind⟩ := ops_ok l c hc
  have st := symRun_reloc sym ind code s pc trivial
  rw [next,ops_len]
  cases h : plainAt l c
  · rw [h] at st
    refine ⟨_,st,?_,rfl,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
    · exact bv_reloc_pc0 base _
    · intro _
      change (addC (.reg .x23) (W _)).eval s = _
      rw [addC_eval]; change s.getReg .x23 + _ = _
      rw [ht]; exact bv_ofNat_add _ _
  · rw [h] at st
    exact ⟨_,st,bv_reloc_pc0 base _,rfl,by simp,SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem index_sum (c : Nat) (hc : c < 22) : (W c <<< 3)+(W c <<< 4) = W (24*c) := by
  have all : ∀ i : Fin 22, (W i.val <<< 3)+(W i.val <<< 4) = W (24*i.val) := by decide +kernel
  exact all ⟨c,hc⟩


shrincs_block arithp52 := symRun {} Header.p52.arith 0x1000#64 4
shrincs_block arithp53 := symRun {} Header.p53.arith 0x1000#64 8
shrincs_block arithshort := symRun {} Header.short.arith 0x1000#64 6
shrincs_block arithp42 := symRun {} Header.p42.arith 0x1000#64 6
shrincs_block aritha53 := symRun {} Header.a53.arith 0x1000#64 5
shrincs_block aritha42 := symRun {} Header.a42.arith 0x1000#64 5


theorem calc_run (d : Header) (hc : c < 22) (zero : d = .p52 → c = 0) (code : CodeAt image base d.arith)
    (pc : s.pc = base) (r : s.getReg .x13 = W c)
    (a : s.getReg .x21 = W src) (q : s.getReg .x26 = 0x1000#64) :
    ∃ t, Steps image s d.arith.length d.arith.length t ∧ t.pc = next base d.arith ∧
      t.getReg .x6 = W (src+24*c) ∧ t.getReg .x16 = d.count (s.getReg .x8) (layerBit (s.getReg .x24)) ∧
      (d.plain = true → t.getReg .x10 = 0x1000#64) ∧
      RegsPreserved [.x6,.x7,.x10,.x16] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have math : s.getReg .x21 + ((s.getReg .x13 <<< 3) + (s.getReg .x13 <<< 4)) =
      W (src+24*c) := by rw [a,r,index_sum c hc]; exact bv_ofNat_add _ _
  cases d
  · have ptr : s.getReg .x21 + (s.getReg .x13 <<< 3) = W (src+24*c) := by
      rw [a,r,zero rfl]; simp [W]
    exact ⟨_,symRun_reloc arithp52 rfl code s pc trivial,bv_reloc_pc0 base 16,ptr,rfl,(fun _ => q),
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc arithp53 rfl code s pc trivial,bv_reloc_pc0 base 32,math,rfl,(fun _ => q),
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc arithshort rfl code s pc trivial,bv_reloc_pc0 base 24,math,rfl,(fun _ => q),
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc arithp42 rfl code s pc trivial,bv_reloc_pc0 base 24,math,rfl,(fun _ => q),
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc aritha53 rfl code s pc trivial,bv_reloc_pc0 base 20,math,rfl,by simp [Header.plain],
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc aritha42 rfl code s pc trivial,bv_reloc_pc0 base 20,math,rfl,by simp [Header.plain],
      SymState.regsPreserved rfl s _,fun _ => rfl⟩


shrincs_block fetchStartBlock := symRun {} fetchStart 0x1000#64 5

theorem load_run {z : Node} (code : CodeAt image base fetchStart) (pc : s.pc = base)
    (sp : Space src dst) (hc : c < 22) (pos : s.getReg .x6 = W (src+24*c))
    (inp : NodeAt s (W (src+24*c)) z)
    (r : s.getReg .x13 = W c) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = next base fetchStart ∧
      NodeRegs t .x28 .x29 .x30 z ∧
      t.getReg .x13 = ((W c <<< 28) ||| s.getReg .x24) ∧
      RegsPreserved [.x13,.x28,.x29,.x30] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h8 := sp.src8
  have lim := sp.srcHi
  have st := symRun_reloc fetchStartBlock rfl code s pc (by
    change accessValid (s.getReg .x6 + 16#64) 8 = true ∧
      accessValid (s.getReg .x6 + 8#64) 8 = true ∧
      accessValid (s.getReg .x6 + 0#64) 8 = true
    rw [pos]
    have v (k : Nat) (h : k ≤ 16) (e : k%8 = 0) :
        accessValid (W (src+24*c) + W k) 8 = true := by
      rw [W,W,bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
    exact ⟨v 16 le_rfl rfl,v 8 (by decide) rfl,v 0 (by decide) rfl⟩)
  refine ⟨_,st,bv_reloc_pc0 base 20,?_,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · rw [← pos] at inp
    exact inp
  · rw [← r]; rfl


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

private theorem dispatch_run (d : Bool) (a : Word) (even : ((north a d) &&& ~~~1#64) = north a d)
    (code : CodeAt image base [dispatch d]) (hp : s.pc = base) (h : s.getReg .x8 = a) :
    Steps image s 1 1 (s.setPC (north a d)) := by
  have hf := CodeAt.fetch_at code 0 (dispatch d) rfl s (by simpa using hp)
  have dec : decodeInstruction (dispatch d) =
      some (.base (.JALR .x0 .x8 (if d then 4 else 8))) := by cases d <;> rfl
  refine Steps.step (hf.trans dec) ?_ (Steps.refl _)
  cases d <;>
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,h,signExtend12,north] at even ⊢ <;>
    rw [even]

private theorem table_jump (mode : GoodMode l tr) (sites : Sites image)
    (code : CodeAt image base [dispatch (plainAt l c)])
    (hp : s.pc = base) (h : s.getReg .x8 = anchor l tr) :
    Steps image s 2 2 (s.setPC (walkPC l c tr)) := by
  have all : ∀ (i : Fin 4) (b d : Bool),
      (north (anchor i b) d &&& ~~~1#64) = north (anchor i b) d ∧
      JumpOK (north (anchor i b) d) (walkPC i (if d then 0 else 13) b) := by decide +kernel
  generalize ep : plainAt l c = p at code ⊢
  have t := dispatch_run p _ (all l tr p).1 code hp h
  have s0 := sites.entry l tr mode
  have link : jumpAt image (north (anchor l tr) p) (walkPC l (if p then 0 else 13) tr) := by
    cases p
    · exact CodeAt.sub s0 2 1 (by simp [headerBlock])
    · exact CodeAt.sub s0 1 1 (by simp [headerBlock])
  have eq : walkPC l (if p then 0 else 13) tr = walkPC l c tr := by
    have h0 : plainAt l 0 = true := by fin_cases l <;> decide
    have h1 : plainAt l 13 = false := by fin_cases l <;> decide
    unfold walkPC target plainTarget
    cases p <;> simp [h0,h1,ep]
  have st := t.trans (jump_run (all l tr p).2 link rfl)
  rw [eq] at st
  exact st


theorem drive {pc0 : Word} (sp : Space src dst) (hi : lf < 1024)
    (hc : c < (row91 l).size) (md : GoodMode l tr) (links : Sites image)
    (origin : next base (operands l c) = site l c)
    (code : CodeAt image base (operands l c))
    (call : CodeAt image (next base (operands l c)) [callWord l c])
    (pc : s.pc = base) (mode : s.getReg .x8 = anchor l tr)
    (g : GenAtBase tab l tree lf src dst x c v s)
    (dest : pc0 = walkPC l c tr) :
    ∃ t, Steps image s (7+(which l c).extra) (7+(which l c).extra) t ∧
      WalkAtBase tab pc0 l lf c 0 ((row91 l).top c) (x c) t ∧
      RegsPreserved walkRegs (s.setReg .x4 (site l c + 4#64)) t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have nz : (row91 l).top c ≠ 0 := by
    have := (row91 l).shape.2.2.1
    unfold S54F.Row.top S54F.Row.width; split <;> omega
  obtain ⟨a,sa,pa,ac,ap,ra,ma⟩ := ops_run hc code pc g.x23
  obtain ⟨dec,toPc,_⟩ := checked l c hc
  have link := go ((CodeAt.fetch_at call 0 (callWord l c) rfl a (by simpa using pa)).trans (isCall_eq _ _ dec))
  let d := which l c
  let b := (a.setReg .x4 (site l c+4)).setPC d.pc
  have ab : Steps image a 1 1 b := by
    rw [pa,origin,toPc] at link
    exact link
  have rb : RegsPreserved walkRegs (s.setReg .x4 (site l c+4)) b := by
    intro r hr
    have e := ra.mono (show ∀ i ∈ ([.x13,.x17] : List Reg), i ∈ walkRegs by decide) r hr
    cases r <;> first | rfl | exact e
  have mb (p) : b.getMem p = s.getMem p := ma p
  have xb : b.getReg .x8 = anchor l tr := (ra _ (by decide)).trans mode
  obtain ⟨arith,q⟩ := split_code (links.headers d)
  obtain ⟨head,jumpCode⟩ := split_code q
  have zero : d = .p52 → c = 0 := by
    unfold d which
    split_ifs <;> intro e <;> first | assumption | contradiction
  obtain ⟨f,bf,pf,ptr,cnt,plain,rf,mf⟩ := calc_run d cl zero arith (show b.pc = d.pc from rfl)
    ac ((ra _ (by decide)).trans g.x21) ((ra _ (by decide)).trans g.x26)
  have data : NodeAt f (W (src+24*c)) (x c) := by
    simp only [NodeAt,mf,mb]; exact g.inputs c hc
  obtain ⟨u,fu,pu,nd,word,ru,mu⟩ := load_run head pf sp cl ptr data
    ((rf _ (by decide)).trans ac)
  have reg : RegsPreserved walkRegs (s.setReg .x4 (site l c + 4#64)) u :=
    (rb.trans (c := walkRegs) rf (fun _ h => h) (by decide)).trans ru (fun _ h => h) (by decide)
  obtain ⟨kind,exactN⟩ := plan l c hc
  rw [show d.plain = plainAt l c from kind] at jumpCode
  have tail := table_jump md links jumpCode pu ((ru _ (by decide)).trans ((rf _ (by decide)).trans xb))
  have run := (((sa.trans ab).trans bf).trans fu).trans tail
  have num : countOps l c + 1 + d.arith.length + 5 + 2 = 7+d.extra := by
    have ki : d.plain = plainAt l c := kind
    unfold countOps; rw [← ki]; cases d <;> rfl
  rw [num] at run
  refine ⟨_,run,⟨?_,nd,(reg .x5 (by decide)).trans g.x5,(reg .x11 (by decide)).trans g.x11,
    (reg .x12 (by decide)).trans g.x12,?_,?_,(reg .x25 (by decide)).trans g.x25,
    (reg .x27 (by decide)).trans g.x27,?_⟩,reg,fun a => (mu a).trans ((mf a).trans (mb a))⟩
  · rw [loopPC,if_neg nz,dest]; rfl
  · have hdr := packHdr0_fHt l lf c (by omega) (by omega) (by omega)
    rw [BitVec.or_comm] at hdr
    change u.getReg .x13 = _
    rw [word,rf .x24 (by decide),show b.getReg .x24 = s.getReg .x24 from ra .x24 (by decide),g.x24]
    exact hdr
  · change u.getReg .x16 = _
    have h24 : b.getReg .x24 = (W l.val <<< 12) ||| (W lf <<< 16) :=
      (ra _ (by decide)).trans g.x24
    rw [ru _ (by decide),cnt,xb,h24,layerBit_eq]; exact exactN tr md
  · split
    next h =>
      exact (ru _ (by decide)).trans (plain (kind.trans (decide_eq_true h)))
    next h =>
      change u.getReg .x17 = _
      rw [ru _ (by decide),rf _ (by decide)]
      exact ap (decide_eq_false h)

end Trace.Compact
end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine

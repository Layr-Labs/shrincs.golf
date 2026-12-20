-- Modified 2026-12-19 (Yukon, signer 2B): one walk pair with the trace step `T` at 0x4130 (`walkWords`, `Sites.walks`); dispatch blocks at 0x29d0..0x2a20 (`heads`); `walk_run`/`ord_walk` with the call through x7.
-- Modified 2026-12-19 (Yukon, signer M1): the leaf chains of every layer run one 78-word loop at 0x2a20 (chain index in x8 bits 16+); `head_run`/`tail_run` replace the unrolled lists and headers.
-- Modified 2026-12-16 by PiHiker. Share the ordinary and recorded fold programs.
import ShrincsGolfCandidate.Match.Machine.FoldRun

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
    {s t u : MachineState} {x : S54F.Sends} {v : S54F.Table} {tr : Bool} {tab : Nat}


def saved (l : Fin 4) : Word :=
  if l.val = 3 then 0x2a14 else if l.val = 1 then 0x29f4 else 0x29e8
def ordinary (l : Fin 4) : Word :=
  if l.val = 1 then 0x29dc else 0x29d0
def anchor (l : Fin 4) (trace : Bool) := if trace then saved l else ordinary l
def core (_ : Fin 4) : Word := 0x2a20
def key (l : Fin 4) (tr : Bool) (c : Nat) : Word := anchor l tr + (W c <<< 16)

/-- Yukon, signer 2B: one plain walk (0x4130), one absorbing walk (0x4180), the closing word (0x41dc)
and the trace step `T` (0x41e0) serve every layer and mode. Each step first calls `T` through x7. -/
def walkWords : List (BitVec 32) := [
  0x0b0003ef#32,0x028f1313#32,0x00d36333#32,0x00653023#32,0x01c53823#32,0x01d53c23#32,0x00000073#32,0x00063e03#32,
  0x00863e83#32,0x01063f03#32,0x03bf7f33#32,0x007e9e93#32,0x007ede93#32,0x039f1313#32,0x006eeeb3#32,0x007f5f13#32,
  0x019686b3#32,0xfff80813#32,0xfa081ce3#32,0x0600006f#32,0x060003ef#32,0x028f1313#32,0x00d36333#32,0x0008d503#32,
  0xffc88893#32,0xff853383#32,0x00736333#32,0x00653023#32,0x01c53823#32,0x01d53c23#32,0x00000073#32,0x00063e03#32,
  0x00863e83#32,0x01063f03#32,0x03bf7f33#32,0x007e9e93#32,0x007ede93#32,0x039f1313#32,0x006eeeb3#32,0x007f5f13#32,
  0x019686b3#32,0xfff80813#32,0xfa0814e3#32,0x00020393#32,0x22047313#32,0x00030e63#32,0x01cfb023#32,0x01dfb423#32,
  0x20047313#32,0x00031863#32,0x01efb823#32,0x018f8f93#32,0x00038067#32,0x004fd313#32,0x006f1333#32,0x0067e7b3#32,
  0x010f8f93#32,0x3ffff313#32,0xfe0314e3#32,0x00f73023#32,0x00870713#32,0x00000793#32,0x00038067#32]

theorem walkWords_length : walkWords.length = 63 := rfl

def walkPC (l : Fin 4) (c : Nat) (_ : Bool) : Word := if plainAt l c then 0x4130 else 0x4180

def jump (rd : Nat) (a : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (0x6f + 128*rd + (a/2%1024)*2^21 + (a/2048%2)*2^20 +
    (a/4096%256)*2^12 + (a/1048576%2)*2^31)
def GoodMode (l : Fin 4) (trace : Bool) := trace = true ∨ l.val < 3
instance (l : Fin 4) (tr : Bool) : Decidable (GoodMode l tr) := by unfold GoodMode; infer_instance

def goWord (a b : Word) := jump 0 ((b-a).toNat%2^21)
def jumpAt (im : Image) (a b : Word) : Prop := CodeAt im a [goWord a b]

def north (b : Word) (p : Bool) : Word := b + (if p then 4 else 8)

def headerBlock (l : Fin 4) (tr : Bool) :=
  let a := anchor l tr
  [goWord a (core l), goWord (a+4) (walkPC l 0 tr), goWord (a+8) (walkPC l 13 tr)]

/-- The five dispatch blocks at 0x29d0..0x2a20; five never-run words sit before the top block. -/
def heads :=
  headerBlock 0 false ++ (headerBlock 1 false ++ (headerBlock 0 true ++ (headerBlock 1 true ++
    (List.replicate 5 0x00100073#32 ++ headerBlock 3 true))))

theorem heads_len : heads.length = 20 := by decide +kernel

structure Sites (im : Image) : Prop where
  walks : CodeAt im 0x4130 walkWords
  entry : ∀ l tr, GoodMode l tr → CodeAt im (anchor l tr) (headerBlock l tr)

theorem sites (code : CodeAt image 0x29d0 heads) (walks : CodeAt image 0x4130 walkWords) : Sites image := by
  obtain ⟨o0,q⟩ := split_code code
  obtain ⟨o1,q⟩ := split_code q
  obtain ⟨s0,q⟩ := split_code q
  obtain ⟨s1,q⟩ := split_code q
  obtain ⟨_,s3⟩ := split_code q
  refine ⟨walks,?_⟩
  intro l tr mode
  cases tr
  · fin_cases l
    · exact o0
    · exact o1
    · exact o0
    · exact False.elim ((by decide : ¬ GoodMode 3 false) mode)
  · fin_cases l; exacts [s0,s1,s0,s3]

/-! ### The chain loop

Chain `c` of every layer runs the same 78 words at `0x2a20`; `x8` holds the dispatch address plus
`c <<< 16`. The walk returns to `0x2ab0`; the loop exits at the `ret` word `0x2b58`. -/

def leafCode (_ : Fin 4) : List (BitVec 32) := [
  0x01045393#32,0x00339313#32,0x00439813#32,0x01030333#32,0x006a8333#32,0x00033e03#32,0x00833e83#32,0x01033f03#32,
  0x000d0513#32,0x00245313#32,0x00137313#32,0xfff30693#32,0x00b6f693#32,0x02a00813#32,0x00736663#32,0x00845813#32,
  0x03f87813#32,0x00d80833#32,0x00c30313#32,0x0263e063#32,0x406388b3#32,0x00188893#32,0x00269393#32,0x0ac38393#32,
  0x027888b3#32,0x017888b3#32,0xffc88893#32,0x01045393#32,0x0063b333#32,0x00231313#32,0x01c39693#32,0x0186e6b3#32,
  0x03041393#32,0x0303d393#32,0x406383b3#32,0x00838267#32,0x01045393#32,0x00245313#32,0x00137313#32,0x01230813#32,
  0x0703f263#32,0xffa80813#32,0x0103b833#32,0x00184813#32,0x00687833#32,0x010383b3#32,0x0013f313#32,0x0013d393#32,
  0x00339813#32,0x00639393#32,0x010383b3#32,0x016383b3#32,0x00431813#32,0x00780833#32,0x03c83423#32,0x03d83823#32,
  0x02930813#32,0x010f1f33#32,0x00030663#32,0x0003b303#32,0x006f6f33#32,0x01e3b023#32,0x00010337#32,0x00640433#32,
  0xf01ff06f#32,0x410383b3#32,0x00339313#32,0x00439393#32,0x006383b3#32,0x009383b3#32,0x01c3b023#32,0x01d3b423#32,
  0x01e3b823#32,0xff030313#32,0xfc0318e3#32,0x03041413#32,0x03045413#32,0x00000813#32]
def cut (i k : Nat) := ((leafCode 0).drop i).take k

theorem seg {im : Image} {l : Fin 4} (code : CodeAt im 0x2a20 (leafCode l)) (i k : Nat) (a : Word)
    (ha : (0x2a20 : Word) + BitVec.ofNat 64 (4*i) = a) (hk : i + k ≤ 78 := by decide) :
    CodeAt im a (cut i k) := ha ▸ CodeAt.sub code i k hk

shrincs_block h1 := symRun {} (cut 0 15) 0x2a20#64 15
shrincs_block h2 := symRun {} (cut 15 2) 0x2a5c#64 2
shrincs_block h3 := symRun {} (cut 17 3) 0x2a64#64 3
shrincs_block h4 := symRun {} (cut 20 7) 0x2a70#64 7
shrincs_block h5 := symRun {} (cut 27 9) 0x2a8c#64 9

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




/-! Values the loop computes from `x8`. -/
def vc (k : Word) := k >>> ((16#64).toNat % 64)
def vp (k : Word) := k >>> ((2#64).toNat % 64) &&& 1#64
def vt (k : Word) := vp k + 18446744073709551615#64 &&& 11#64
def vs (k : Word) := k >>> ((8#64).toNat % 64) &&& 63#64
def vm (k : Word) := (vc k - (vp k + 12#64) + 1#64) * (vt k <<< ((2#64).toNat % 64) + 172#64)
def vj (k : Word) := (k <<< ((48#64).toNat % 64) >>> ((48#64).toNat % 64) -
  (if (vc k).ult (vp k + 12#64) = true then 1#64 else 0#64) <<< ((2#64).toNat % 64)) + 8#64 &&& ~~~1#64

def HeadOK (l : Fin 4) (tr : Bool) (c : Nat) : Prop :=
  let k := key l tr c
  vc k = W c ∧ (vp k).ult (vc k) = decide (l.val % 2 < c) ∧
  (if l.val % 2 < c then 42#64 else vs k) + vt k = W ((row91 l).top c) ∧
  (vc k).ult (vp k + 12#64) = plainAt l c ∧
  (plainAt l c = false → vm k + 18446744073709551612#64 =
    W (tabOffset l (c-(row91 l).plain) ((row91 l).top c))) ∧
  vj k = north (anchor l tr) (plainAt l c) ∧
  JumpOK (north (anchor l tr) (plainAt l c)) (walkPC l c tr)
instance (l : Fin 4) (tr : Bool) (c : Nat) : Decidable (HeadOK l tr c) := by unfold HeadOK; infer_instance

theorem head_ok (l : Fin 4) (tr : Bool) (c : Nat) (md : GoodMode l tr) (hc : c < (row91 l).size) :
    HeadOK l tr c := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have all : ∀ (a : Fin 4) (b : Bool) (d : Fin 22), GoodMode a b → d.val < (row91 a).size →
      HeadOK a b d.val := by decide +kernel
  exact all l tr ⟨c,cl⟩ md hc

def headSteps (l : Fin 4) (c : Nat) := 28 + (if l.val % 2 < c then 0 else 2) + (if plainAt l c then 0 else 7)
def headCycles (l : Fin 4) (c : Nat) := headSteps l c + (if plainAt l c then 0 else 3)


private theorem jal_go {im : Image} {a b : Word} (ok : JumpOK a b) (code : jumpAt im a b)
    (hp : s.pc = a) : Steps im s 1 1 (s.setPC b) := jump_run ok code hp

set_option maxHeartbeats 400000 in
theorem head_run {pc0 : Word} (sp : Space src dst) (hlo : lf < 1024)
    (hc : c < (row91 l).size) (md : GoodMode l tr) (links : Sites image)
    (code : CodeAt image 0x2a20 (leafCode l)) (pc : s.pc = 0x2a20)
    (mode : s.getReg .x8 = key l tr c)
    (g : GenAtBase tab l tree lf src dst x c v s)
    (dest : pc0 = walkPC l c tr) :
    ∃ t, Steps image s (headSteps l c) (headCycles l c) t ∧
      WalkAtBase tab pc0 l lf c 0 ((row91 l).top c) (x c) t ∧
      RegsPreserved walkRegs (s.setReg .x4 0x2ab0#64) t ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨k16,b1,cnt,b2,ptr,jv,jok⟩ := head_ok l tr c md hc
  generalize key l tr c = k at k16 b1 cnt b2 ptr jv mode
  simp only [vc,vp,vt,vs,vm,vj] at k16 b1 cnt b2 ptr jv
  simp only [k16] at b1 b2 ptr jv
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have nz : (row91 l).top c ≠ 0 := by
    have := (row91 l).shape.2.2.1
    unfold S54F.Row.top S54F.Row.width; split <;> omega
  have h8 := sp.src8
  have hhi := sp.srcHi
  have idx : s.getReg .x21 + ((s.getReg .x8 >>> ((16#64).toNat % 64) <<< ((3#64).toNat % 64)) +
      (s.getReg .x8 >>> ((16#64).toNat % 64) <<< ((4#64).toNat % 64))) = W (src+24*c) := by
    rw [mode,k16,g.x21]
    rw [show (W c <<< ((3#64).toNat % 64)) + (W c <<< ((4#64).toNat % 64)) = W (24*c) from index_sum c cl]
    exact bv_ofNat_add _ _
  -- words 0..14
  have ob1 : h1.res.obligs s := by
    simp only [Result.obligs,h1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,idx]
    have v (k : Nat) (h : k ≤ 16) (e : k%8 = 0) : accessValid (W (src+24*c) + W k) 8 = true := by
      rw [W,W,bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
    exact ⟨v 16 le_rfl rfl,v 8 (by decide) rfl,v 0 (by decide) rfl⟩
  have st1 := symRun_sound h1 (seg code 0 15 0x2a20 rfl) s pc ob1
  generalize hu1 : h1.res.toState s = u1 at st1
  have r1 : RegsPreserved [.x6,.x7,.x10,.x13,.x16,.x28,.x29,.x30] s u1 := by
    rw [← hu1]; exact SymState.regsPreserved rfl s _
  have m1 : ∀ a, u1.getMem a = s.getMem a := by rw [← hu1]; exact SymState.memEq_of_nil rfl s _
  have u7 : u1.getReg .x7 = W c := by
    rw [← hu1]; simp only [Result.toState,SymState.toState_getReg,h1.res,RegFile.get,RegFile.set,E.eval,BinOp.eval]
    simp only [mode,k16]
  have u6 : u1.getReg .x6 = vp k := by
    rw [← hu1]; simp only [Result.toState,SymState.toState_getReg,h1.res,RegFile.get,RegFile.set,E.eval,BinOp.eval]
    rw [mode]; rfl
  have u13 : u1.getReg .x13 = vt k := by
    rw [← hu1]; simp only [Result.toState,SymState.toState_getReg,h1.res,RegFile.get,RegFile.set,E.eval,BinOp.eval]
    rw [mode]; rfl
  have u16 : u1.getReg .x16 = 42#64 := by
    rw [← hu1]; simp only [Result.toState,SymState.toState_getReg,h1.res,RegFile.get,RegFile.set,E.eval,BinOp.eval]
  have u10 : u1.getReg .x10 = 0x1000#64 := by
    rw [← hu1]; simp only [Result.toState,SymState.toState_getReg,h1.res,RegFile.get,RegFile.set,E.eval,BinOp.eval]
    exact g.x26
  have un : NodeRegs u1 .x28 .x29 .x30 (x c) := by
    have inp := g.inputs c hc
    rw [← hu1]
    unfold NodeRegs NodeAt at *
    simp only [Result.toState,SymState.toState_getReg,h1.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,
      Addr.toE_eval,Addr.eval,idx]
    exact inp
  have pu1 : u1.pc = if l.val % 2 < c then 0x2a64#64 else 0x2a5c#64 := by
    rw [← hu1]; simp only [Result.toState,SymState.toState_pc,h1.res,E.eval,BinOp.eval,CmpOp.eval]
    simp only [mode,k16,b1,decide_eq_true_eq]
  -- words 15..16 (the first one or two chains of a layer)
  obtain ⟨u2,n2,st2,pu2,r2,m2,u216,n2e⟩ : ∃ u2 n2, Steps image u1 n2 n2 u2 ∧ u2.pc = 0x2a64#64 ∧
      RegsPreserved [.x16] u1 u2 ∧ (∀ a, u2.getMem a = u1.getMem a) ∧
      u2.getReg .x16 = (if l.val % 2 < c then 42#64 else
        k >>> ((8#64).toNat % 64) &&& 63#64) ∧ n2 = (if l.val % 2 < c then 0 else 2) := by
    by_cases hs : l.val % 2 < c
    · exact ⟨u1,0,Steps.refl _,by rw [pu1,if_pos hs],RegsPreserved.refl _ _,fun _ => rfl,by rw [u16,if_pos hs],
        by rw [if_pos hs]⟩
    · have st := symRun_sound h2 (seg code 15 2 0x2a5c (by decide)) u1 (by rw [pu1,if_neg hs]) trivial
      refine ⟨_,2,st,rfl,SymState.regsPreserved rfl u1 _,SymState.memEq_of_nil rfl u1 _,?_,by rw [if_neg hs]⟩
      simp only [Result.toState,SymState.toState_getReg,h2.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,
        if_neg hs,r1 .x8 (by decide),mode]
  -- words 17..19
  have st3 := symRun_sound h3 (seg code 17 3 0x2a64 (by decide)) u2 pu2 trivial
  generalize hu3 : h3.res.toState u2 = u3 at st3
  have r3 : RegsPreserved [.x6,.x16] u2 u3 := by rw [← hu3]; exact SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, u3.getMem a = u2.getMem a := by rw [← hu3]; exact SymState.memEq_of_nil rfl u2 _
  have r13 : RegsPreserved [.x6,.x7,.x10,.x13,.x16,.x17,.x28,.x29,.x30] s u3 :=
    (r1.trans r2 (c := [.x6,.x7,.x10,.x13,.x16,.x17,.x28,.x29,.x30]) (by decide) (by decide)).trans r3 (by decide) (by decide)
  have u36 : u3.getReg .x6 = (k >>> ((2#64).toNat % 64) &&& 1#64) + 12#64 := by
    rw [← hu3]; simp only [Result.toState,SymState.toState_getReg,h3.res,RegFile.get,RegFile.set,E.eval,BinOp.eval]
    rw [r2 .x6 (by decide),u6]; rfl
  have u316 : u3.getReg .x16 = W ((row91 l).top c) := by
    rw [← hu3]; simp only [Result.toState,SymState.toState_getReg,h3.res,RegFile.get,RegFile.set,E.eval,BinOp.eval]
    rw [u216,r2 .x13 (by decide),u13]; exact cnt
  have pu3 : u3.pc = if plainAt l c then 0x2a8c#64 else 0x2a70#64 := by
    rw [← hu3]; simp only [Result.toState,SymState.toState_pc,h3.res,E.eval,BinOp.eval,CmpOp.eval]
    simp only [r2 .x7 (by decide),u7,r2 .x6 (by decide),u6,vp,b2]
  -- words 20..26 (absorbing chains)
  obtain ⟨u4,st4,pu4,r4,m4,p4⟩ : ∃ u4, Steps image u3 (if plainAt l c then 0 else 7)
      (if plainAt l c then 0 else 10) u4 ∧ u4.pc = 0x2a8c#64 ∧ RegsPreserved [.x7,.x17] u3 u4 ∧
      (∀ a, u4.getMem a = u3.getMem a) ∧
      (plainAt l c = false → u4.getReg .x17 = pointerBase tab l c ((row91 l).top c)) := by
    cases hp : plainAt l c
    · have st := symRun_sound h4 (seg code 20 7 0x2a70 (by decide)) u3 (by rw [pu3,hp]; rfl) trivial
      refine ⟨_,st,rfl,SymState.regsPreserved rfl u3 _,SymState.memEq_of_nil rfl u3 _,fun _ => ?_⟩
      simp only [Result.toState,SymState.toState_getReg,h4.res,RegFile.get,RegFile.set,E.eval,BinOp.eval]
      rw [r3 .x7 (by decide),r2 .x7 (by decide),u7,u36,r3 .x13 (by decide),r2 .x13 (by decide),u13,
        r13 .x23 (by decide),g.x23]
      have e := ptr hp
      simp only [vt,vp] at e ⊢
      generalize (W c - ((k >>> ((2#64).toNat % 64) &&& 1#64) + 12#64) + 1#64) *
        (((k >>> ((2#64).toNat % 64) &&& 1#64) + 18446744073709551615#64 &&& 11#64) <<< ((2#64).toNat % 64) +
          172#64) = A at e ⊢
      rw [BitVec.add_comm A,BitVec.add_assoc,e]
      exact bv_ofNat_add _ _
    · exact ⟨u3,Steps.refl _,by rw [pu3,hp]; rfl,RegsPreserved.refl _ _,fun _ => rfl,by simp⟩
  -- words 27..35: header, call
  have st5 := symRun_sound h5 (seg code 27 9 0x2a8c (by decide)) u4 pu4 trivial
  generalize hu5 : h5.res.toState u4 = u5 at st5
  have r5 : RegsPreserved [.x4,.x6,.x7,.x13] u4 u5 := by rw [← hu5]; exact SymState.regsPreserved rfl u4 _
  have m5 : ∀ a, u5.getMem a = u4.getMem a := by rw [← hu5]; exact SymState.memEq_of_nil rfl u4 _
  have r15 : RegsPreserved [.x4,.x6,.x7,.x10,.x13,.x16,.x17,.x28,.x29,.x30] s u5 :=
    (r13.trans r4 (c := [.x6,.x7,.x10,.x13,.x16,.x17,.x28,.x29,.x30]) (by decide) (by decide)).trans r5
      (by decide) (by decide)
  have k8 : u4.getReg .x8 = k := (r13.trans r4 (c := [.x6,.x7,.x10,.x13,.x16,.x17,.x28,.x29,.x30])
    (by decide) (by decide) .x8 (by decide)).trans mode
  have u56 : u4.getReg .x6 = (k >>> ((2#64).toNat % 64) &&& 1#64) + 12#64 := (r4 .x6 (by decide)).trans u36
  have u5_4 : u5.getReg .x4 = 0x2ab0#64 := by
    rw [← hu5]; simp only [Result.toState,SymState.toState_getReg,h5.res,RegFile.get,RegFile.set,E.eval,BinOp.eval]
  have u5_13 : u5.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 := by
    rw [← hu5]; simp only [Result.toState,SymState.toState_getReg,h5.res,RegFile.get,RegFile.set,E.eval,BinOp.eval]
    rw [k8,k16,(r13.trans r4 (c := [.x6,.x7,.x10,.x13,.x16,.x17,.x28,.x29,.x30]) (by decide) (by decide)) .x24
      (by decide),g.x24]
    have hdr := packHdr0_fHt l lf c (by omega) (by omega) (by omega)
    rw [BitVec.or_comm] at hdr
    exact hdr
  have pu5 : u5.pc = north (anchor l tr) (plainAt l c) := by
    rw [← hu5]; simp only [Result.toState,SymState.toState_pc,h5.res,E.eval,BinOp.eval,CmpOp.eval]
    simp only [k8,k16,u56]
    rw [show (18446744073709551614#64 : Word) = ~~~1#64 from rfl]
    exact jv
  -- the dispatch word
  have h0 : plainAt l 0 = true := by fin_cases l <;> decide
  have h13 : plainAt l 13 = false := by fin_cases l <;> decide
  have link : jumpAt image (north (anchor l tr) (plainAt l c)) (walkPC l c tr) := by
    have s0 := links.entry l tr md
    cases hp : plainAt l c
    · have e : walkPC l 13 tr = walkPC l c tr := by
        unfold walkPC; simp [h13,hp]
      rw [← e]; exact CodeAt.sub s0 2 1 (by simp [headerBlock])
    · have e : walkPC l 0 tr = walkPC l c tr := by
        unfold walkPC; simp [h0,hp]
      rw [← e]; exact CodeAt.sub s0 1 1 (by simp [headerBlock])
  have st6 := jump_run jok link pu5
  have r25 : RegsPreserved [.x4,.x6,.x7,.x13,.x16,.x17] u1 u5 :=
    ((r2.trans r3 (c := [.x6,.x16]) (by decide) (by decide)).trans r4 (c := [.x6,.x7,.x16,.x17])
      (by decide) (by decide)).trans r5 (by decide) (by decide)
  have run := ((((st1.trans st2).trans st3).trans st4).trans st5).trans st6
  refine ⟨_,run.of_eq ?_ ?_,⟨?_,nrKeep un r25 (by decide),(r15 .x5 (by decide)).trans g.x5,
    (r15 .x11 (by decide)).trans g.x11,(r15 .x12 (by decide)).trans g.x12,u5_13,
    (r5 .x16 (by decide)).trans ((r4 .x16 (by decide)).trans u316),
    (r15 .x25 (by decide)).trans g.x25,(r15 .x27 (by decide)).trans g.x27,?_⟩,?_,?_⟩
  · rw [n2e]; unfold headSteps
    change 15 + _ + 3 + _ + 9 + 1 = _
    split_ifs <;> rfl
  · rw [n2e]; unfold headCycles headSteps
    change 15 + _ + 3 + _ + 9 + 1 = _
    split_ifs <;> rfl
  · rw [loopPC,if_neg nz,dest]; rfl
  · split
    next h => exact (r25 .x10 (by decide)).trans u10
    next h => exact (r5 .x17 (by decide)).trans (p4 (decide_eq_false h))
  · intro r hr
    by_cases e : r = .x4
    · subst e; exact u5_4.trans (MachineState.getReg_setReg_eq (by decide)).symm
    · change u5.getReg r = _
      rw [r15 r (by simp only [List.mem_cons,List.not_mem_nil] at hr ⊢; simp [e] at hr ⊢; tauto),
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm e)]
  · intro a
    exact (m5 a).trans ((m4 a).trans ((m3 a).trans ((m2 a).trans (m1 a))))

shrincs_block e1 := symRun {} (cut 36 5) 0x2ab0#64 5
shrincs_block e2a := symRun {} (cut 41 13) 0x2ac4#64 13
shrincs_block e2b := symRun {} (cut 54 5) 0x2af8#64 5
shrincs_block e3 := symRun {} (cut 59 2) 0x2b0c#64 2
shrincs_block e4 := symRun {} (cut 61 4) 0x2b14#64 4
shrincs_block e5a := symRun {} (cut 65 5) 0x2b24#64 5
shrincs_block e5b := symRun {} (cut 70 5) 0x2b38#64 5
shrincs_block e6 := symRun {} (cut 62 3) 0x2b18#64 3
shrincs_block e7 := symRun {} (cut 75 3) 0x2b4c#64 3

def TailOK (l : Fin 4) (tr : Bool) (c : Nat) : Prop :=
  let k := key l tr c
  vc k = W c ∧ vp k = W (l.val % 2) ∧ k + 65536#64 = key l tr (c+1) ∧
  k <<< ((48#64).toNat % 64) >>> ((48#64).toNat % 64) = anchor l tr
instance (l : Fin 4) (tr : Bool) (c : Nat) : Decidable (TailOK l tr c) := by unfold TailOK; infer_instance

theorem tail_ok (l : Fin 4) (tr : Bool) (c : Nat) (md : GoodMode l tr) (hc : c < (row91 l).size) :
    TailOK l tr c := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have all : ∀ (a : Fin 4) (b : Bool) (d : Fin 22), GoodMode a b → d.val < (row91 a).size →
      TailOK a b d.val := by decide +kernel
  exact all l tr ⟨c,cl⟩ md hc

def tailSteps (l : Fin 4) (c : Nat) :=
  if c < (row91 l).plain + 6 then 27 + 2 * memberIndex (row91 l) c else 18

theorem tail_run {z : Node} (sp : Space src dst) (hc : c < (row91 l).size) (md : GoodMode l tr)
    (code : CodeAt image 0x2a20 (leafCode l)) (pc : u.pc = 0x2ab0)
    (mode : u.getReg .x8 = key l tr c) (x9 : u.getReg .x9 = W dst) (x22 : u.getReg .x22 = 0x3600#64)
    (nd : NodeRegs u .x28 .x29 .x30 z) :
    ∃ t, Steps image u (tailSteps l c) (tailSteps l c) t ∧ RegsPreserved (.x8 :: walkRegs) u t ∧
      Saved dst (row91 l) c u t z ∧
      (c + 1 < (row91 l).size → t.pc = 0x2a20#64 ∧ t.getReg .x8 = key l tr (c+1)) ∧
      (c + 1 = (row91 l).size → t.pc = 0x2b58#64 ∧ t.getReg .x8 = anchor l tr) := by
  obtain ⟨k16,kp,kn,kx⟩ := tail_ok l tr c md hc
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  generalize key l tr c = k at k16 kp kn kx mode
  simp only [vc,vp] at k16 kp
  have st1 := symRun_sound e1 (seg code 36 5 0x2ab0 (by decide)) u pc trivial
  generalize hu1 : e1.res.toState u = u1 at st1
  have r1 : RegsPreserved [.x6,.x7,.x16] u u1 := by rw [← hu1]; exact SymState.regsPreserved rfl u _
  have m1 : ∀ a, u1.getMem a = u.getMem a := by rw [← hu1]; exact SymState.memEq_of_nil rfl u _
  have u7 : u1.getReg .x7 = W c := by
    rw [← hu1]; simp only [Result.toState,SymState.toState_getReg,e1.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,mode,k16]
  have u6 : u1.getReg .x6 = W (l.val % 2) := by
    rw [← hu1]; simp only [Result.toState,SymState.toState_getReg,e1.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,mode,kp]
  have u16 : u1.getReg .x16 = W (l.val % 2) + 18#64 := by
    rw [← hu1]; simp only [Result.toState,SymState.toState_getReg,e1.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,mode,kp]
  have pu1 : u1.pc = if c < (row91 l).plain + 6 then 0x2ac4#64 else 0x2b24#64 := by
    rw [← hu1]; simp only [Result.toState,SymState.toState_pc,e1.res,E.eval,BinOp.eval,CmpOp.eval,mode,k16,kp]
    fin_cases l <;> interval_cases c <;> first | rfl | (exfalso; revert hc; decide)
  have k1 : u1.getReg .x8 = k := (r1 .x8 (by decide)).trans mode
  have n1 : NodeRegs u1 .x28 .x29 .x30 z := nrKeep nd r1 (by decide)
  have x22' : u1.getReg .x22 = 0x3600#64 := (r1 .x22 (by decide)).trans x22
  have hs := (row91 l).shape.1
  have hsz : (row91 l).size = (row91 l).plain + 9 := rfl
  by_cases hpair : c < (row91 l).plain + 6
  · -- a pair record
    let i := pairIndex (row91 l) c
    let h := memberIndex (row91 l) c
    have hi : i < 10 := by unfold i pairIndex; split <;> omega
    have hh : h ≤ 1 := by unfold h memberIndex; split <;> omega
    have st2 := symRun_sound e2a (seg code 41 13 0x2ac4 (by decide)) u1 (by rw [pu1,if_pos hpair]) trivial
    generalize hu2 : e2a.res.toState u1 = u2 at st2
    have r2 : RegsPreserved [.x6,.x7,.x16] u1 u2 := by rw [← hu2]; exact SymState.regsPreserved rfl u1 _
    have m2 : ∀ a, u2.getMem a = u1.getMem a := by rw [← hu2]; exact SymState.memEq_of_nil rfl u1 _
    have u27 : u2.getReg .x7 = W (pairA i) := by
      rw [← hu2]; simp only [Result.toState,SymState.toState_getReg,e2a.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,u7,u6,u16,x22']
      unfold i
      fin_cases l <;> interval_cases c <;> first | decide | (exfalso; revert hc hpair; decide)
    have u26 : u2.getReg .x6 = W h := by
      rw [← hu2]; simp only [Result.toState,SymState.toState_getReg,e2a.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,u7,u6,u16,x22']
      unfold h
      fin_cases l <;> interval_cases c <;> first | decide | (exfalso; revert hc hpair; decide)
    have u216 : u2.getReg .x16 = W (pairA i + 16*h) := by
      rw [← hu2]; simp only [Result.toState,SymState.toState_getReg,e2a.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,u7,u6,u16,x22']
      unfold h i
      fin_cases l <;> interval_cases c <;> first | decide | (exfalso; revert hc hpair; decide)
    have pu2 : u2.pc = 0x2af8#64 := by
      rw [← hu2]; simp only [Result.toState,SymState.toState_pc,e2a.res,E.eval]
    have n2 : NodeRegs u2 .x28 .x29 .x30 z := nrKeep n1 r2 (by decide)
    have bA : pairA i + 16*h + 56 ≤ 0x38d0 := by unfold pairA; omega
    have st3 := symRun_sound e2b (seg code 54 5 0x2af8 (by decide)) u2 pu2 (by
      simp only [Result.obligs,e2b.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u216]
      rw [W,bv_ofNat_add,bv_ofNat_add]
      exact ⟨ofNat_valid (by unfold pairA; omega) (by omega),ofNat_valid (by unfold pairA; omega) (by omega)⟩)
    generalize hu3 : e2b.res.toState u2 = u3 at st3
    have r3 : RegsPreserved [.x16,.x30] u2 u3 := by rw [← hu3]; exact SymState.regsPreserved rfl u2 _
    have m3 : ∀ a, u3.getMem a = if a = W (pairA i + 16 * h) + 48#64 then u2.getReg .x29
        else if a = W (pairA i + 16 * h) + 40#64 then u2.getReg .x28 else u2.getMem a := by
      rw [← hu3]; intro a; simp only [Result.toState,SymState.toState_getMem,e2b.res,memEval,E.eval,BinOp.eval,Addr.eval,u216]
    have u330 : u3.getReg .x30 = u2.getReg .x30 <<< ((W h + 41#64).toNat % 64) := by
      rw [← hu3]; simp only [Result.toState,SymState.toState_getReg,e2b.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,u26]
    have pu3 : u3.pc = if (W h == 0#64) = true then 0x2b14#64 else 0x2b0c#64 := by
      rw [← hu3]; simp only [Result.toState,SymState.toState_pc,e2b.res,E.eval,BinOp.eval,CmpOp.eval,u26]
    have u37 : u3.getReg .x7 = W (pairA i) := (r3 .x7 (by decide)).trans u27
    have ne (a : Word) (n : Nat) (hn : n < 2^64) (h : a.toNat ≠ n) : a ≠ W n := by
      intro e; subst e; exact h (bv_ofNat_toNat_of_lt hn)
    have hA : pairA i + 56 ≤ 0x38d0 := by unfold pairA; omega
    have w40 : W (pairA i + 16 * h) + 40#64 = W (pairA i + 16 * h + 40) := bv_ofNat_add _ _
    have w48 : W (pairA i + 16 * h) + 48#64 = W (pairA i + 16 * h + 48) := bv_ofNat_add _ _
    have nW (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) (h : a ≠ b) : W a ≠ W b := ofNat_ne ha hb h
    have mA : u3.getMem (W (pairA i)) = u.getMem (W (pairA i)) := by
      rw [m3,w48,w40,if_neg (nW _ _ (by omega) (by omega) (by omega)),if_neg (nW _ _ (by omega) (by omega) (by omega)),m2,m1]
    have hi30 : u2.getReg .x30 = W (nodeHiBit z) := n2.2.2
    obtain ⟨u4,n4,st4,pu4,r4,m4,x30v,n4e⟩ : ∃ u4 n4, Steps image u3 n4 n4 u4 ∧ u4.pc = 0x2b14#64 ∧
        RegsPreserved [.x6,.x30] u3 u4 ∧ (∀ a, u4.getMem a = u3.getMem a) ∧
        u4.getReg .x30 = (if h = 0 then W (nodeHiBit z) <<< 41
          else (W (nodeHiBit z) <<< 42) ||| u.getMem (W (pairA i))) ∧ n4 = 2*h := by
      rcases (show h = 0 ∨ h = 1 by omega) with e|e
      · refine ⟨u3,0,Steps.refl _,by rw [pu3,e]; rfl,RegsPreserved.refl _ _,fun _ => rfl,?_,by rw [e]⟩
        rw [if_pos e,u330,hi30,e]; rfl
      · have st := symRun_sound e3 (seg code 59 2 0x2b0c (by decide)) u3 (by rw [pu3,e]; rfl) (by
          simp only [Result.obligs,e3.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u37,BitVec.add_zero]
          exact ofNat_valid (by unfold pairA; omega) (by omega))
        refine ⟨_,2,st,rfl,SymState.regsPreserved rfl u3 _,SymState.memEq_of_nil rfl u3 _,?_,by rw [e]⟩
        simp only [Result.toState,SymState.toState_getReg,e3.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,
          Addr.toE_eval,Addr.eval,u37,BitVec.add_zero,mA,u330,hi30,if_neg (show h ≠ 0 by omega),e]
        rfl
    have st5 := symRun_sound e4 (seg code 61 4 0x2b14 (by decide)) u4 pu4 (by
      simp only [Result.obligs,e4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,(r4 .x7 (by decide)).trans u37,BitVec.add_zero]
      exact ofNat_valid (by unfold pairA; omega) (by omega))
    generalize hu5 : e4.res.toState u4 = t at st5
    have r5 : RegsPreserved [.x6,.x8] u4 t := by rw [← hu5]; exact SymState.regsPreserved rfl u4 _
    have m5 : ∀ a, t.getMem a = if a = W (pairA i) then u4.getReg .x30 else u4.getMem a := by
      rw [← hu5]; simp only [Result.toState,SymState.toState_getMem,e4.res,memEval,E.eval,BinOp.eval,Addr.eval,
        (r4 .x7 (by decide)).trans u37,BitVec.add_zero]
      intro a; trivial
    have pt : t.pc = 0x2a20#64 := by
      rw [← hu5]; simp only [Result.toState,SymState.toState_pc,e4.res,E.eval]
    have t8 : t.getReg .x8 = k + 65536#64 := by
      rw [← hu5]; simp only [Result.toState,SymState.toState_getReg,e4.res,RegFile.get,RegFile.set,E.eval,BinOp.eval]
      rw [r4 .x8 (by decide),r3 .x8 (by decide),r2 .x8 (by decide),k1]
    have hlt : pairA i + 40 + 16*h + 8 < 2^64 := by unfold pairA; omega
    have es : e1.res.steps = 5 ∧ e1.res.cycles = 5 ∧ e2a.res.steps = 13 ∧ e2a.res.cycles = 13 ∧
        e2b.res.steps = 5 ∧ e2b.res.cycles = 5 ∧ e4.res.steps = 4 ∧ e4.res.cycles = 4 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨t,?_,?_,?_,fun _ => ⟨pt,t8.trans kn⟩,fun e => by unfold S54F.Row.size at e; omega⟩
    · have run := (((st1.trans st2).trans st3).trans st4).trans st5
      unfold tailSteps; rw [if_pos hpair]
      refine run.of_eq ?_ ?_ <;> (rw [n4e]; simp only [es]; omega)
    · exact ((((r1.trans r2 (c := .x8 :: walkRegs) (by decide) (by decide)).trans r3 (c := .x8 :: walkRegs)
        (by decide) (by decide)).trans r4 (c := .x8 :: walkRegs) (by decide) (by decide)).trans r5 (by decide) (by decide))
    · rw [Saved,if_pos hpair]
      refine ⟨fun a a0 a1 a2 => ?_,?_,?_⟩
      · have a1' : a.toNat ≠ pairA i + 40 + 16*h := a1
        have a2' : a.toNat ≠ pairA i + 48 + 16*h := a2
        rw [m5,if_neg (ne a (pairA i) (by omega) a0),m4,m3,w48,w40,
          if_neg (ne a (pairA i + 16*h + 48) (by omega) (by omega)),
          if_neg (ne a (pairA i + 16*h + 40) (by omega) (by omega)),m2,m1]
      · refine ⟨?_,?_⟩
        · change t.getMem (W (pairA i + 40 + 16*h)) = _
          rw [m5,if_neg (nW _ _ (by omega) (by omega) (by omega)),m4,m3,w48,w40,
            if_neg (nW _ _ (by omega) (by omega) (by omega)),if_pos (by congr 1; omega)]
          exact (r2 .x28 (by decide)).trans n1.1
        · change t.getMem (W (pairA i + 40 + 16*h + 8)) = _
          rw [m5,if_neg (nW _ _ (by omega) (by omega) (by omega)),m4,m3,w48,if_pos (by congr 1; omega)]
          exact (r2 .x29 (by decide)).trans n1.2.1
      · change t.getMem (W (pairA i)) = _
        rw [m5,if_pos rfl,x30v]
        rcases (show h = 0 ∨ h = 1 by omega) with e|e
        · rw [if_pos e,if_pos e]; rfl
        · rw [if_neg (by omega),if_neg (by omega)]; rfl
  · -- a root
    let j := c - ((row91 l).plain + 6)
    have hj : j < 3 := by unfold j; omega
    have hdst := sp.dstHi
    have hd8 := sp.dst8
    have st2 := symRun_sound e5a (seg code 65 5 0x2b24 (by decide)) u1 (by rw [pu1,if_neg hpair]) trivial
    generalize hu2 : e5a.res.toState u1 = u2 at st2
    have r2 : RegsPreserved [.x6,.x7] u1 u2 := by rw [← hu2]; exact SymState.regsPreserved rfl u1 _
    have m2 : ∀ a, u2.getMem a = u1.getMem a := by rw [← hu2]; exact SymState.memEq_of_nil rfl u1 _
    have u27 : u2.getReg .x7 = W (dst + 24*j) := by
      rw [← hu2]; simp only [Result.toState,SymState.toState_getReg,e5a.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,u7,u6,u16,
        (r1 .x9 (by decide)).trans x9]
      rw [show W (dst + 24*j) = W (24*j) + W dst from by rw [Nat.add_comm]; exact (bv_ofNat_add _ _).symm]
      refine congrArg (· + W dst) ?_
      unfold j
      fin_cases l <;> interval_cases c <;> first | decide | (exfalso; revert hc hpair; decide)
    have u26 : u2.getReg .x6 = W (8*j) := by
      rw [← hu2]; simp only [Result.toState,SymState.toState_getReg,e5a.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,u7,u6,u16]
      unfold j
      fin_cases l <;> interval_cases c <;> first | decide | (exfalso; revert hc hpair; decide)
    have pu2 : u2.pc = 0x2b38#64 := by
      rw [← hu2]; simp only [Result.toState,SymState.toState_pc,e5a.res,E.eval]
    have hb : dst + 24*j + 24 ≤ 0x100000 := by omega
    have st3 := symRun_sound e5b (seg code 70 5 0x2b38 (by decide)) u2 pu2 (by
      simp only [Result.obligs,e5b.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u27]
      rw [W,bv_ofNat_add,bv_ofNat_add,BitVec.add_zero]
      exact ⟨ofNat_valid (by omega) (by omega),ofNat_valid (by omega) (by omega),ofNat_valid (by omega) (by omega)⟩)
    generalize hu3 : e5b.res.toState u2 = u3 at st3
    have r3 : RegsPreserved [.x6] u2 u3 := by rw [← hu3]; exact SymState.regsPreserved rfl u2 _
    have m3 : ∀ a, u3.getMem a = if a = W (dst + 24*j) + 16#64 then u2.getReg .x30
        else if a = W (dst + 24*j) + 8#64 then u2.getReg .x29
        else if a = W (dst + 24*j) then u2.getReg .x28 else u2.getMem a := by
      rw [← hu3]; intro a; simp only [Result.toState,SymState.toState_getMem,e5b.res,memEval,E.eval,BinOp.eval,Addr.eval,u27,
        BitVec.add_zero]
    have pu3 : u3.pc = if j = 2 then 0x2b4c#64 else 0x2b18#64 := by
      rw [← hu3]; simp only [Result.toState,SymState.toState_pc,e5b.res,E.eval,BinOp.eval,CmpOp.eval,u26]
      interval_cases j <;> decide
    have es : e1.res.steps = 5 ∧ e1.res.cycles = 5 ∧ e5a.res.steps = 5 ∧ e5a.res.cycles = 5 ∧
        e5b.res.steps = 5 ∧ e5b.res.cycles = 5 ∧ e6.res.steps = 3 ∧ e6.res.cycles = 3 ∧
        e7.res.steps = 3 ∧ e7.res.cycles = 3 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have w8 : W (dst + 24*j) + 8#64 = W (dst + 24*j + 8) := bv_ofNat_add _ _
    have w16 : W (dst + 24*j) + 16#64 = W (dst + 24*j + 16) := bv_ofNat_add _ _
    have ne (a : Word) (n : Nat) (hn : n < 2^64) (h : a.toNat ≠ n) : a ≠ W n := by
      intro e; subst e; exact h (bv_ofNat_toNat_of_lt hn)
    have k3 : u3.getReg .x8 = k := (r3 .x8 (by decide)).trans ((r2 .x8 (by decide)).trans k1)
    have r13 : RegsPreserved [.x6,.x7,.x16] u u3 :=
      (r1.trans r2 (c := [.x6,.x7,.x16]) (by decide) (by decide)).trans r3 (by decide) (by decide)
    have save : RootWrite dst u u3 j z := by
      refine ⟨fun a ha => ?_,?_⟩
      · rw [m3,w16,w8,if_neg (ne _ _ (by omega) (by omega)),if_neg (ne _ _ (by omega) (by omega)),
          if_neg (ne _ _ (by omega) (by omega)),m2,m1]
      · have n2 := nrKeep n1 r2 (by decide)
        have nW (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) (h : a ≠ b) : W a ≠ W b := ofNat_ne ha hb h
        refine ⟨?_,?_,?_⟩
        · change u3.getMem (W (dst+24*j)) = _
          rw [m3,w16,w8,if_neg (nW _ _ (by omega) (by omega) (by omega)),
            if_neg (nW _ _ (by omega) (by omega) (by omega)),if_pos rfl]
          exact n2.1
        · change u3.getMem (W (dst+24*j) + 8#64) = _
          rw [m3,w16,w8,if_neg (nW _ _ (by omega) (by omega) (by omega)),if_pos rfl]
          exact n2.2.1
        · change u3.getMem (W (dst+24*j) + 16#64) = _
          rw [m3,w16,if_pos rfl]
          exact n2.2.2
    by_cases last : j = 2
    · have st4 := symRun_sound e7 (seg code 75 3 0x2b4c (by decide)) u3 (by rw [pu3,if_pos last]) trivial
      generalize hu4 : e7.res.toState u3 = t at st4
      have r4 : RegsPreserved [.x8,.x16] u3 t := by rw [← hu4]; exact SymState.regsPreserved rfl u3 _
      have m4 : ∀ a, t.getMem a = u3.getMem a := by rw [← hu4]; exact SymState.memEq_of_nil rfl u3 _
      refine ⟨t,?_,(r13.trans r4 (c := .x8 :: walkRegs) (by decide) (by decide)),?_,fun e => by unfold j at last; omega,
        fun _ => ⟨?_,?_⟩⟩
      · have run := ((st1.trans st2).trans st3).trans st4
        unfold tailSteps; rw [if_neg hpair]
        refine run.of_eq ?_ ?_ <;> (simp only [es])
      · rw [Saved,if_neg hpair]
        exact ⟨fun a ha => (m4 a).trans (save.mem a ha),by unfold NodeAt; rw [m4,m4,m4]; exact save.node⟩
      · rw [← hu4]; simp only [Result.toState,SymState.toState_pc,e7.res,E.eval]
      · rw [← hu4]; simp only [Result.toState,SymState.toState_getReg,e7.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,k3]
        exact kx
    · have st4 := symRun_sound e6 (seg code 62 3 0x2b18 (by decide)) u3 (by rw [pu3,if_neg last]) trivial
      generalize hu4 : e6.res.toState u3 = t at st4
      have r4 : RegsPreserved [.x6,.x8] u3 t := by rw [← hu4]; exact SymState.regsPreserved rfl u3 _
      have m4 : ∀ a, t.getMem a = u3.getMem a := by rw [← hu4]; exact SymState.memEq_of_nil rfl u3 _
      refine ⟨t,?_,(r13.trans r4 (c := .x8 :: walkRegs) (by decide) (by decide)),?_,fun _ => ⟨?_,?_⟩,
        fun e => by unfold j at last; unfold S54F.Row.size at e; omega⟩
      · have run := ((st1.trans st2).trans st3).trans st4
        unfold tailSteps; rw [if_neg hpair]
        refine run.of_eq ?_ ?_ <;> (simp only [es])
      · rw [Saved,if_neg hpair]
        exact ⟨fun a ha => (m4 a).trans (save.mem a ha),by unfold NodeAt; rw [m4,m4,m4]; exact save.node⟩
      · rw [← hu4]; simp only [Result.toState,SymState.toState_pc,e6.res,E.eval]
      · rw [← hu4]; simp only [Result.toState,SymState.toState_getReg,e6.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,k3]
        exact kn

/-! ### Yukon, signer 2B: the walk pair and its trace step

Each walk step is `jal x7,T` followed by FoldRun's `bodyCode p (some _)`; the backward branch
returns to the call word. After the last hash the plain walk jumps to the closing word
`addi x7,x4,0`, which the absorbing walk reaches by falling through. It runs `T` once more and
`T` returns to the chain loop through x7. `T` reads the mode from x8: `x8 &&& 0x220 ≠ 0` for a
recorded leaf, `x8 &&& 0x200 ≠ 0` for the packed T3 trace. -/

variable {z : Node} {K R : Word} {st : Nat}

def tcut (i k : Nat) := (walkWords.drop i).take k

theorem tseg {im : Image} (code : CodeAt im 0x4130 walkWords) (i k : Nat) (a : Word)
    (ha : (0x4130 : Word) + BitVec.ofNat 64 (4*i) = a) (hk : i + k ≤ 63 := by decide) :
    CodeAt im a (tcut i k) := ha ▸ CodeAt.sub code i k hk

shrincs_block tb1 := symRun {} (tcut 44 2) 0x41e0#64 2
shrincs_block tb2 := symRun {} (tcut 46 4) 0x41e8#64 4
shrincs_block tb3 := symRun {} (tcut 50 3) 0x41f8#64 3
shrincs_block tb4 := symRun {} (tcut 52 1) 0x4200#64 1
shrincs_block tb5 := symRun {} (tcut 53 6) 0x4204#64 6
shrincs_block tb6 := symRun {} (tcut 59 4) 0x421c#64 4

def ModeOK (l : Fin 4) (tr : Bool) (c : Nat) : Prop :=
  let k := key l tr c
  (k &&& 544#64 = 0#64 ↔ tr = false) ∧ (k &&& 512#64 = 0#64 ↔ (tr = false ∨ isTop l = false))
instance (l : Fin 4) (tr : Bool) (c : Nat) : Decidable (ModeOK l tr c) := by unfold ModeOK; infer_instance

theorem mode_ok (l : Fin 4) (tr : Bool) (c : Nat) (md : GoodMode l tr) (hc : c < (row91 l).size) :
    ModeOK l tr c := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have all : ∀ (a : Fin 4) (b : Bool) (d : Fin 22), GoodMode a b → d.val < (row91 a).size →
      ModeOK a b d.val := by decide +kernel
  exact all l tr ⟨c,cl⟩ md hc

theorem t_test (sites : Sites image) (pc : s.pc = 0x41e0) :
    ∃ u, Steps image s 2 2 u ∧
      u.pc = (if s.getReg .x8 &&& 544#64 = 0#64 then 0x4200#64 else 0x41e8#64) ∧
      RegsPreserved [.x6] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧ u.getReg .x6 = s.getReg .x8 &&& 544#64 := by
  have st := symRun_sound tb1 (tseg sites.walks 44 2 0x41e0 (by decide)) s pc trivial
  refine ⟨_,st,?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _,?_⟩
  · simp only [Result.toState,SymState.toState_pc,tb1.res,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq]
  · simp only [Result.toState,SymState.toState_getReg,tb1.res,RegFile.get,RegFile.set,E.eval,BinOp.eval]

theorem t_ret (sites : Sites image) (pc : s.pc = 0x4200) :
    ∃ u, Steps image s 1 1 u ∧ u.pc = s.getReg .x7 &&& ~~~1#64 ∧ RegsPreserved [] s u ∧
      (∀ a, u.getMem a = s.getMem a) := by
  have st := symRun_sound tb4 (tseg sites.walks 52 1 0x4200 (by decide)) s pc trivial
  refine ⟨_,st,?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState,SymState.toState_pc,tb4.res,E.eval,BinOp.eval]
  rfl

/-- An ordinary leaf: `T` returns at once. -/
theorem t_skip (sites : Sites image) (pc : s.pc = 0x41e0) (k8 : s.getReg .x8 &&& 544#64 = 0#64) :
    ∃ u, Steps image s 3 3 u ∧ u.pc = s.getReg .x7 &&& ~~~1#64 ∧ RegsPreserved [.x6] s u ∧
      (∀ a, u.getMem a = s.getMem a) := by
  obtain ⟨u,st,pu,ru,mu,_⟩ := t_test sites pc
  rw [if_pos k8] at pu
  obtain ⟨v,sv,pv,rv,mv⟩ := t_ret sites pu
  refine ⟨v,st.trans sv,by rw [pv,ru .x7 (by decide)],ru.trans rv (by decide) (by decide),
    fun a => (mv a).trans (mu a)⟩

theorem t_wide (sites : Sites image) (pc : s.pc = 0x41e0) (hl : isTop l = false) (hi : i < limit l)
    (m1 : ¬ s.getReg .x8 &&& 544#64 = 0#64) (m2 : s.getReg .x8 &&& 512#64 = 0#64)
    (reg : NodeRegs s .x28 .x29 .x30 z) (cur : Cursor l i s) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = s.getReg .x7 &&& ~~~1#64 ∧ Put l i z s t := by
  have bound : l.val < 3 := by simp [isTop] at hl; omega
  obtain ⟨eq,al,ub⟩ := SFit.active_room l bound
  simp only [limit,Cursor,hl,Bool.false_eq_true,if_false,W] at cur hi
  have h8 : wide l i % 8 = 0 := by unfold wide; omega
  have lim : wide l i + 24 ≤ activeBase (l.val+1) := by unfold wide; omega
  obtain ⟨u1,st1,pu1,r1,mu1,_⟩ := t_test sites pc
  rw [if_neg m1] at pu1
  have c1 : u1.getReg .x31 = BitVec.ofNat 64 (wide l i) := (r1 .x31 (by decide)).trans cur
  have k1 : u1.getReg .x8 = s.getReg .x8 := r1 .x8 (by decide)
  have a8 : BitVec.ofNat 64 (wide l i) + 8#64 = BitVec.ofNat 64 (wide l i+8) := bv_ofNat_add _ _
  have a16 : BitVec.ofNat 64 (wide l i) + 16#64 = BitVec.ofNat 64 (wide l i+16) := bv_ofNat_add _ _
  have st2 := symRun_sound tb2 (tseg sites.walks 46 4 0x41e8 (by decide)) u1 pu1 (by
    simp only [Result.obligs,tb2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,c1,a8,BitVec.add_zero]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  generalize hu2 : tb2.res.toState u1 = u2 at st2
  have pu2 : u2.pc = 0x41f8#64 := by
    rw [← hu2]; simp only [Result.toState,SymState.toState_pc,tb2.res,E.eval,BinOp.eval,CmpOp.eval,k1,m2]
    rfl
  have r2 : RegsPreserved [.x6] u1 u2 := by rw [← hu2]; exact SymState.regsPreserved rfl u1 _
  have m2' : ∀ a, u2.getMem a = if a = BitVec.ofNat 64 (wide l i+8) then u1.getReg .x29
      else if a = BitVec.ofNat 64 (wide l i) then u1.getReg .x28 else u1.getMem a := by
    rw [← hu2]; intro a
    simp only [Result.toState,SymState.toState_getMem,tb2.res,memEval,Addr.eval,E.eval,c1,a8,BitVec.add_zero]
  have c2 : u2.getReg .x31 = BitVec.ofNat 64 (wide l i) := (r2 .x31 (by decide)).trans c1
  have st3 := symRun_sound tb3 (tseg sites.walks 50 3 0x41f8 (by decide)) u2 pu2 (by
    simp only [Result.obligs,tb3.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,c2,a16]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  generalize hu3 : tb3.res.toState u2 = t at st3
  have r3 : RegsPreserved [.x31] u2 t := by rw [← hu3]; exact SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (wide l i+16) then u2.getReg .x30 else u2.getMem a := by
    rw [← hu3]; intro a
    simp only [Result.toState,SymState.toState_getMem,tb3.res,memEval,Addr.eval,E.eval,c2,a16]
  have pt : t.pc = s.getReg .x7 &&& ~~~1#64 := by
    rw [← hu3]; simp only [Result.toState,SymState.toState_pc,tb3.res,E.eval,BinOp.eval]
    rw [r2 .x7 (by decide),r1 .x7 (by decide)]; rfl
  have t31 : t.getReg .x31 = BitVec.ofNat 64 (wide l i) + 24#64 := by
    rw [← hu3]; simp only [Result.toState,SymState.toState_getReg,tb3.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,c2]
  have rs : RegsPreserved changes s t := (r1.trans r2 (c := changes) (by decide) (by decide)).trans r3 (by decide) (by decide)
  have x29 : u1.getReg .x29 = s.getReg .x29 := r1 .x29 (by decide)
  have x28' : u1.getReg .x28 = s.getReg .x28 := r1 .x28 (by decide)
  have x30 : u2.getReg .x30 = s.getReg .x30 := (r2 .x30 (by decide)).trans (r1 .x30 (by decide))
  have mem (a : Word) (ha : a.toNat < wide l i ∨ wide l i+24 ≤ a.toNat) : t.getMem a = s.getMem a := by
    rw [m3,m2',mu1]
    split_ifs with h1 h2 h3 <;> first | rfl | (subst a; simp only [BitVec.toNat_ofNat] at ha; omega)
  refine ⟨t,(st1.trans st2).trans st3,pt,rs,?_,?_,?_,?_⟩
  · intro a ha
    apply mem
    have := ha _ (List.mem_singleton_self _)
    simp [slab,hl] at this
    unfold wide; omega
  · simp only [Cursor,hl,Bool.false_eq_true,if_false,t31,W,bv_ofNat_add]
    unfold wide; congr 1
  · simp only [Point,hl,Bool.false_eq_true,if_false,NodeAt,W,a8,a16,m3,m2',x30,x29,x28',reg.1,reg.2.1,reg.2.2,if_true]
    repeat' rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
    exact ⟨rfl,rfl,trivial⟩
  · intro j hj y old
    simp only [Point,hl,Bool.false_eq_true,if_false,W] at old ⊢
    apply node_keep (by unfold wide; omega) old
    intro a ha hb
    exact mem a (by unfold wide at *; omega)

theorem t_pack_head (sites : Sites image) (pc : s.pc = 0x41e0) (hi : i < points)
    (m1 : ¬ s.getReg .x8 &&& 544#64 = 0#64) (m2 : ¬ s.getReg .x8 &&& 512#64 = 0#64)
    (reg : NodeRegs s .x28 .x29 .x30 z) (cur : s.getReg .x31 = W (dataAddr i)) :
    ∃ t, Steps image s 12 12 t ∧
      t.pc = (if (i+1)%64 = 0 then 0x421c#64 else 0x4200#64) ∧
      RegsPreserved [.x6,.x15,.x31] s t ∧
      t.getReg .x31 = W (dataAddr (i+1)) ∧
      t.getReg .x15 = insertBit (s.getReg .x15) i z ∧ lowAt t (dataAddr i) z ∧
      MemEqOutside [(dataAddr i,dataAddr i+16)] s t := by
  have ub : dataAddr i + 16 ≤ 0x6f2780 := (SFit.cache_room i hi).1
  have h8 : dataAddr i % 8 = 0 := by unfold dataAddr; omega
  have a8 : W (dataAddr i) + 8#64 = W (dataAddr i+8) := bv_ofNat_add _ _
  unfold W at a8
  obtain ⟨u1,st1,pu1,r1,mu1,_⟩ := t_test sites pc
  rw [if_neg m1] at pu1
  have c1 : u1.getReg .x31 = BitVec.ofNat 64 (dataAddr i) := (r1 .x31 (by decide)).trans cur
  have k1 : u1.getReg .x8 = s.getReg .x8 := r1 .x8 (by decide)
  have st2 := symRun_sound tb2 (tseg sites.walks 46 4 0x41e8 (by decide)) u1 pu1 (by
    simp only [Result.obligs,tb2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,c1,a8,BitVec.add_zero]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  generalize hu2 : tb2.res.toState u1 = u2 at st2
  have pu2 : u2.pc = 0x4204#64 := by
    rw [← hu2]; simp only [Result.toState,SymState.toState_pc,tb2.res,E.eval,BinOp.eval,CmpOp.eval,k1,
      bne_iff_ne,ne_eq,m2,not_false_eq_true,↓reduceIte]
  have r2 : RegsPreserved [.x6] u1 u2 := by rw [← hu2]; exact SymState.regsPreserved rfl u1 _
  have m2' : ∀ a, u2.getMem a = if a = BitVec.ofNat 64 (dataAddr i+8) then u1.getReg .x29
      else if a = BitVec.ofNat 64 (dataAddr i) then u1.getReg .x28 else u1.getMem a := by
    rw [← hu2]; intro a
    simp only [Result.toState,SymState.toState_getMem,tb2.res,memEval,Addr.eval,E.eval,c1,a8,BitVec.add_zero]
  have c2 : u2.getReg .x31 = BitVec.ofNat 64 (dataAddr i) := (r2 .x31 (by decide)).trans c1
  have st3 := symRun_sound tb5 (tseg sites.walks 53 6 0x4204 (by decide)) u2 pu2 trivial
  generalize hu3 : tb5.res.toState u2 = t at st3
  have r3 : RegsPreserved [.x6,.x15,.x31] u2 t := by rw [← hu3]; exact SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, t.getMem a = u2.getMem a := by rw [← hu3]; exact SymState.memEq_of_nil rfl u2 _
  have x30 : u2.getReg .x30 = s.getReg .x30 := (r2 .x30 (by decide)).trans (r1 .x30 (by decide))
  have x15 : u2.getReg .x15 = s.getReg .x15 := (r2 .x15 (by decide)).trans (r1 .x15 (by decide))
  have rs : RegsPreserved [.x6,.x15,.x31] s t :=
    (r1.trans r2 (c := [.x6,.x15,.x31]) (by decide) (by decide)).trans r3 (by decide) (by decide)
  refine ⟨t,(st1.trans st2).trans st3,?_,rs,?_,?_,?_,?_⟩
  · rw [← hu3]
    simp only [Result.toState,SymState.toState_pc,tb5.res,E.eval,BinOp.eval,CmpOp.eval,c2,bne_iff_ne,
      ne_eq,beq_iff_eq]
    have bd := boundary hi
    unfold W at bd
    by_cases h : (i+1)%64 = 0
    · rw [if_neg (not_not.mpr (bd.mpr h)),if_pos h]
    · rw [if_pos (fun e => h (bd.mp e)),if_neg h]
  · rw [← hu3]
    change u2.getReg .x31 + 16#64 = _
    rw [c2,W,bv_ofNat_add]; rfl
  · have sh : (W (dataAddr i) >>> (4 : Nat)).toNat % 64 = i%64 := by
      rw [BitVec.toNat_ushiftRight,W,bv_ofNat_toNat_of_lt (by omega),Nat.shiftRight_eq_div_pow]
      unfold dataAddr; omega
    rw [← hu3]
    change u2.getReg .x15 ||| (u2.getReg .x30 <<< ((u2.getReg .x31 >>> (4 : Nat)).toNat%64)) = _
    rw [c2,x15,x30,show BitVec.ofNat 64 (dataAddr i) = W (dataAddr i) from rfl,sh,reg.2.2]; rfl
  · simp only [lowAt,m3,m2',(r1 .x28 (by decide)),(r1 .x29 (by decide)),reg.1,reg.2.1,if_true]
    rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
    exact ⟨rfl,trivial⟩
  · intro a ha
    simp only [List.forall_mem_singleton] at ha
    rw [m3,m2',mu1]
    split_ifs with h h <;> first | rfl | subst a; simp only [BitVec.toNat_ofNat] at ha; omega

theorem t_emit (sites : Sites image) (hi : i < points) (pc : s.pc = 0x421c)
    (cur : s.getReg .x14 = W (bitAddr i)) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = s.getReg .x7 &&& ~~~1#64 ∧
      RegsPreserved [.x14,.x15] s t ∧ t.getReg .x14 = W (bitAddr i+8) ∧ t.getReg .x15 = 0 ∧
      t.getMem (W (bitAddr i)) = s.getReg .x15 ∧
      ∀ a, a ≠ W (bitAddr i) → t.getMem a = s.getMem a := by
  have ub : bitAddr i + 8 ≤ 0x6fe5d0 := (SFit.cache_room i hi).2.1
  have h8 : bitAddr i % 8 = 0 := by unfold bitAddr; change (0x6f2780+_)%8 = 0; omega
  have run := symRun_sound tb6 (tseg sites.walks 59 4 0x421c (by decide)) s pc (by
    simp only [Result.obligs,tb6.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,cur,BitVec.add_zero,W,and_true]
    exact ofNat_valid h8 (by omega))
  refine ⟨_,run,?_,SymState.regsPreserved rfl s _,?_,rfl,?_,?_⟩
  · simp only [Result.toState,SymState.toState_pc,tb6.res,E.eval,BinOp.eval]; rfl
  · change s.getReg .x14 + 8#64 = _
    rw [cur]; exact bv_ofNat_add _ _
  · simp only [Result.toState,SymState.toState_getMem,tb6.res,memEval,Addr.eval,E.eval,cur,BitVec.add_zero,if_true]
  · intro a ha
    simp only [Result.toState,SymState.toState_getMem,tb6.res,memEval,Addr.eval,E.eval,cur,BitVec.add_zero,if_neg ha]

theorem t_top (sites : Sites image) (pc : s.pc = 0x41e0) (hl : isTop l = true) (hi : i < points)
    (m1 : ¬ s.getReg .x8 &&& 544#64 = 0#64) (m2 : ¬ s.getReg .x8 &&& 512#64 = 0#64)
    (reg : NodeRegs s .x28 .x29 .x30 z) (cur : Cursor l i s) :
    ∃ t k, Steps image s k k t ∧ t.pc = s.getReg .x7 &&& ~~~1#64 ∧
      k + 1 + putCost l i = putCost l (i+1) ∧ Put l i z s t := by
  rw [Cursor,if_pos hl] at cur
  obtain ⟨u,run,pu,ru,x31,bits,low,mu⟩ := t_pack_head sites pc hi m1 m2 reg cur.1
  have x14 := (ru .x14 (by decide)).trans cur.2.1
  have x7 : u.getReg .x7 = s.getReg .x7 := ru .x7 (by decide)
  have ub : dataAddr i + 16 ≤ bitmap := (SFit.cache_room i hi).1
  have ub' : bitAddr i + 8 ≤ cacheEnd := (SFit.cache_room i hi).2.1
  have : cacheEnd = 0x6fe5d0 := rfl
  have : bitmap = 0x6f2780 := rfl
  have step :
      ∃ t k, Steps image u k k t ∧ t.pc = s.getReg .x7 &&& ~~~1#64 ∧
        13+k + putCost l i = putCost l (i+1) ∧ RegsPreserved [.x14,.x15] u t ∧
        t.getReg .x14 = W (bitAddr (i+1)) ∧
        (∀ b, (i+1)%64 ≤ b → (t.getReg .x15).getLsbD b = false) ∧
        acc t (i+1) i = u.getReg .x15 ∧ (∀ a, a ≠ W (bitAddr i) → t.getMem a = u.getMem a) := by
    by_cases full : (i+1)%64 = 0
    · rw [if_pos full] at pu
      obtain ⟨t,st,pt,rt,addr,zero,mem,keep⟩ := t_emit sites hi pu x14
      refine ⟨t,4,st,by rw [pt,x7],?_,rt,?_,?_,?_,keep⟩
      · simp only [putCost,hl,if_true]; omega
      · rw [addr,show bitAddr i+8 = bitAddr (i+1) by unfold bitAddr; omega]
      · simp [zero]
      · rw [acc,if_neg (by omega)]; exact mem
    · rw [if_neg full] at pu
      obtain ⟨t,st,pt,rt,mt⟩ := t_ret sites pu
      refine ⟨t,1,st,by rw [pt,x7],?_,rt.mono (by decide),?_,?_,?_,fun a _ => mt a⟩
      · simp only [putCost,hl,if_true]; omega
      · rw [rt .x14 (by decide),x14,show bitAddr i = bitAddr (i+1) by unfold bitAddr; omega]
      · intro b hb
        rw [rt .x15 (by decide),bits,insert_bit,cur.2.2 b (by omega),decide_eq_false (show b ≠ i%64 by omega)]
        rfl
      · rw [acc,if_pos (by omega),rt .x15 (by decide)]
  obtain ⟨t,k,st,pt,cost,rt,a14,free,here,other⟩ := step
  have ba : bitmap ≤ bitAddr i := Nat.le_add_right _ _
  have mem (a : Word) (ha : a.toNat < dataAddr i ∨ dataAddr i+16 ≤ a.toNat)
      (ne : a.toNat ≠ bitAddr i) : t.getMem a = s.getMem a := by
    rw [other _ (by intro eq; apply ne; rw [eq,W,bv_ofNat_toNat_of_lt (by omega)])]
    exact mu a (by simpa using ha)
  have oldBit (j : Nat) (hj : j ≤ i) :
      (acc t (i+1) j).getLsbD (j%64) =
        ((acc s i j).getLsbD (j%64) || (decide (j = i) && z.getLsbD 128)) := by
    by_cases same : j/64 = i/64
    · have eq : acc t (i+1) j = acc t (i+1) i := by simp only [acc,bitAddr,same]
      rw [eq,here,bits,insert_bit,acc,if_pos same]
      simp only [show (j%64 = i%64) = (j=i) by apply propext; omega]
    · have bj : bitmap ≤ bitAddr j ∧ bitAddr j < bitAddr i := by unfold bitAddr; omega
      have bj' : (W (bitAddr j)).toNat = bitAddr j := bv_ofNat_toNat_of_lt (by omega)
      rw [acc,if_neg (by omega),acc,if_neg same,mem _ (by omega) (by omega),
        decide_eq_false (show j ≠ i by omega)]
      simp
  refine ⟨t,12+k,run.trans st,pt,by omega,ru.trans rt (by decide) (by decide),?_,?_,?_,?_⟩
  · intro a ha
    simp [slab,hl] at ha
    have : 0x100000 ≤ dataAddr i := Nat.le_add_right _ _
    apply mem <;> omega
  · rw [Cursor,if_pos hl]
    exact ⟨(rt _ (by decide)).trans x31,a14,free⟩
  · rw [Point,if_pos hl,oldBit i le_rfl,acc,if_pos rfl,cur.2.2 _ le_rfl]
    refine ⟨?_,by simp⟩
    rw [lowAt,other _ (ofNat_ne (by omega) (by omega) (by omega)),
      other _ (ofNat_ne (by omega) (by omega) (by omega))]
    exact low
  · intro j hj y old
    rw [Point,if_pos hl] at old ⊢
    rw [oldBit j hj.le,decide_eq_false hj.ne]
    refine ⟨?_,by simpa using old.2⟩
    have earlier : dataAddr j+16 ≤ dataAddr i := by unfold dataAddr; omega
    rw [lowAt,mem,mem (BitVec.ofNat 64 (dataAddr j+8))]
    · exact old.1
    all_goals rw [bv_ofNat_toNat_of_lt (by omega)]; omega

/-- A recorded leaf: `T` stores the node and returns through x7. -/
theorem t_put (sites : Sites image) (pc : s.pc = 0x41e0)
    (m1 : ¬ s.getReg .x8 &&& 544#64 = 0#64) (m2 : s.getReg .x8 &&& 512#64 = 0#64 ↔ isTop l = false)
    (hi : i < limit l) (reg : NodeRegs s .x28 .x29 .x30 z) (cur : Cursor l i s) :
    ∃ t k, Steps image s k k t ∧ t.pc = s.getReg .x7 &&& ~~~1#64 ∧
      k + 1 + putCost l i = putCost l (i+1) ∧ Put l i z s t := by
  cases h : isTop l with
  | false =>
    obtain ⟨t,r,p,q⟩ := t_wide sites pc h hi m1 (m2.mpr h) reg cur
    exact ⟨t,9,r,p,by simp [putCost,h]; omega,q⟩
  | true =>
    rw [limit,if_pos h] at hi
    exact t_top sites pc h hi m1 (fun e => by have := m2.mp e; rw [h] at this; exact Bool.noConfusion this) reg cur

shrincs_block cw1 := symRun {} (tcut 0 1) 0x4130#64 1
shrincs_block cw2 := symRun {} (tcut 20 1) 0x4180#64 1
shrincs_block xw1 := symRun {} (tcut 19 1) 0x417c#64 1
shrincs_block xw2 := symRun {} (tcut 43 1) 0x41dc#64 1

/-- The first word of a walk step's body: the word after the call. -/
def wbase (l : Fin 4) (c : Nat) : Word := walkPC l c true + 4

theorem w_body (sites : Sites image) : BodyAt image (wbase l c) (plainAt l c) (some true) := by
  apply bodyAt
  unfold wbase walkPC
  cases plainAt l c
  · exact tseg sites.walks 21 22 _ (by decide)
  · exact tseg sites.walks 1 18 _ (by decide)

theorem w_call (sites : Sites image) (pc : s.pc = walkPC l c true) :
    ∃ u, Steps image s 1 1 u ∧ u.pc = 0x41e0 ∧ u.getReg .x7 = wbase l c ∧
      RegsPreserved [.x7] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  unfold walkPC at pc; unfold wbase walkPC
  cases hp : plainAt l c <;> simp only [hp,Bool.false_eq_true,if_false,if_true] at pc ⊢
  · have st := symRun_sound cw2 (tseg sites.walks 20 1 0x4180 (by decide)) s pc trivial
    exact ⟨_,st,rfl,rfl,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · have st := symRun_sound cw1 (tseg sites.walks 0 1 0x4130 (by decide)) s pc trivial
    exact ⟨_,st,rfl,rfl,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem w_exit (sites : Sites image) (pc : s.pc = exitPC (wbase l c) (plainAt l c)) :
    ∃ u, Steps image s (exitJump l c + 1) (exitJump l c + 1) u ∧ u.pc = 0x41e0 ∧
      u.getReg .x7 = s.getReg .x4 ∧ RegsPreserved [.x7] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  unfold wbase walkPC exitPC at pc; unfold exitJump
  have last {s : MachineState} (pc : s.pc = 0x41dc) :
      ∃ u, Steps image s 1 1 u ∧ u.pc = 0x41e0 ∧ u.getReg .x7 = s.getReg .x4 ∧
        RegsPreserved [.x7] s u ∧ ∀ a, u.getMem a = s.getMem a := by
    have st := symRun_sound xw2 (tseg sites.walks 43 1 0x41dc (by decide)) s pc trivial
    refine ⟨_,st,rfl,?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    simp only [Result.toState,SymState.toState_getReg,xw2.res,RegFile.get,RegFile.set,E.eval,BinOp.eval,
      BitVec.add_zero]
  cases hp : plainAt l c <;> simp only [hp,Bool.false_eq_true,if_false,if_true] at pc ⊢
  · exact last (by rw [pc]; decide)
  · have st := symRun_sound xw1 (tseg sites.walks 19 1 0x417c (by decide)) s (by rw [pc]; decide) trivial
    obtain ⟨u,su,pu,u7,ru,mu⟩ := last (s := xw1.res.toState s) rfl
    refine ⟨u,st.trans su,pu,u7,
      (SymState.regsPreserved (clob := []) rfl s _).trans ru (c := [.x7]) (by decide) (by decide),
      fun a => (mu a).trans (SymState.memEq_of_nil rfl s _ a)⟩

/-- The call word and the trace step of a recorded leaf. -/
theorem p_call (sites : Sites image) (pc : s.pc = walkPC l c true)
    (m1 : ¬ s.getReg .x8 &&& 544#64 = 0#64) (m2 : s.getReg .x8 &&& 512#64 = 0#64 ↔ isTop l = false)
    (hi : i < limit l) (reg : NodeRegs s .x28 .x29 .x30 z) (cur : Cursor l i s) :
    ∃ t k, Steps image s k k t ∧ t.pc = wbase l c ∧ k + putCost l i = putCost l (i+1) ∧ Put l i z s t := by
  obtain ⟨u,su,pu,u7,ru,mu⟩ := w_call sites pc
  have k8 : u.getReg .x8 = s.getReg .x8 := ru .x8 (by decide)
  have cu : Cursor l i u := by
    unfold Cursor at cur ⊢; rw [ru .x31 (by decide),ru .x14 (by decide),ru .x15 (by decide)]; exact cur
  obtain ⟨t,k,st,pt,hk,q⟩ := t_put sites pu (k8 ▸ m1) (k8 ▸ m2) hi (nrKeep reg ru (by decide)) cu
  refine ⟨t,1+k,su.trans st,?_,by omega,⟨ru.trans q.regs (by decide) (by decide),
    fun a ha => (q.mem a ha).trans (mu a),q.cursor,?_,?_⟩⟩
  · rw [pt,u7]; unfold wbase walkPC; cases plainAt l c <;> decide
  · simpa only [Point,acc,lowAt,NodeAt,mu] using q.point
  · intro j hj y old
    apply q.keep j hj y
    unfold Point acc lowAt NodeAt at old ⊢
    simpa only [mu,ru .x15 (by decide)] using old

/-- The closing words and the last trace step of a recorded leaf; `T` returns through x4. -/
theorem p_exit (sites : Sites image) (pc : s.pc = exitPC (wbase l c) (plainAt l c))
    (m1 : ¬ s.getReg .x8 &&& 544#64 = 0#64) (m2 : s.getReg .x8 &&& 512#64 = 0#64 ↔ isTop l = false)
    (hi : i < limit l) (reg : NodeRegs s .x28 .x29 .x30 z) (cur : Cursor l i s) :
    ∃ t k, Steps image s k k t ∧ t.pc = s.getReg .x4 &&& ~~~1#64 ∧
      k + putCost l i = putCost l (i+1) + exitJump l c ∧ Put l i z s t := by
  obtain ⟨u,su,pu,u7,ru,mu⟩ := w_exit sites pc
  have k8 : u.getReg .x8 = s.getReg .x8 := ru .x8 (by decide)
  have cu : Cursor l i u := by
    unfold Cursor at cur ⊢; rw [ru .x31 (by decide),ru .x14 (by decide),ru .x15 (by decide)]; exact cur
  obtain ⟨t,k,st,pt,hk,q⟩ := t_put sites pu (k8 ▸ m1) (k8 ▸ m2) hi (nrKeep reg ru (by decide)) cu
  refine ⟨t,exitJump l c + 1 + k,su.trans st,by rw [pt,u7],by omega,⟨ru.trans q.regs (by decide) (by decide),
    fun a ha => (q.mem a ha).trans (mu a),q.cursor,?_,?_⟩⟩
  · simpa only [Point,acc,lowAt,NodeAt,mu] using q.point
  · intro j hj y old
    apply q.keep j hj y
    unfold Point acc lowAt NodeAt at old ⊢
    simpa only [mu,ru .x15 (by decide)] using old

theorem advance_walk (q : Put l i z s t) (pc : t.pc = wbase l c)
    (h : WalkAt (walkPC l c true) l lf c st (n+1) z s) :
    WalkAt (wbase l c) l lf c st (n+1) z t := by
  have r := q.regs
  refine ⟨pc,nrKeep h.regs r (by decide),(r _ (by decide)).trans h.x5,
    (r _ (by decide)).trans h.x11,(r _ (by decide)).trans h.x12,
    (r _ (by decide)).trans h.x13,(r _ (by decide)).trans h.x16,
    (r _ (by decide)).trans h.x25,(r _ (by decide)).trans h.x27,?_⟩
  rw [r .x10 (by decide),r .x17 (by decide)]
  exact h.src

theorem resume_walk (n : Nat) : resumePC (wbase l c) (some true) (n+1) = walkPC l c true := by
  simp only [resumePC,Nat.succ_ne_zero,if_false,wbase,rewind]
  exact BitVec.add_sub_cancel _ _

/-- A recorded walk: each step calls `T`, the last `T` returns through x4. -/
theorem walk_run (sp : Space src dst) (hlo : lf < 1024) (hc : c < (row91 l).size) (sites : Sites image)
    (m1 : ¬ K &&& 544#64 = 0#64) (m2 : K &&& 512#64 = 0#64 ↔ isTop l = false)
    (height : st + n = (row91 l).top c) (hi : i+n < limit l)
    (g : GenAt l tree lf src dst x c v s) (cur : Cursor l i s)
    (k8 : s.getReg .x8 = K) (k4 : s.getReg .x4 = R)
    (h : WalkAt (resumePC (wbase l c) (some true) n) l lf c st n z s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c n st z) (cost l c i n).steps
      fun t a k => t.pc = R &&& ~~~1#64 ∧
        NodeRegs t .x28 .x29 .x30 (a ((row91 l).top c)) ∧ GenAt l tree lf src dst x c v t ∧
        Move l dst i (i+n+1) s t ∧ (∀ j ≤ n, Point l (i+n+1) (i+j) t (a (st+j))) ∧
        k = cost l c i n := by
  have body := w_body (l := l) (c := c) sites
  induction n generalizing st s z i with
  | zero =>
    have pc : s.pc = exitPC (wbase l c) (plainAt l c) := by
      rw [h.pc]; unfold loopPC resumePC
      rw [if_pos rfl,if_pos rfl]
    obtain ⟨t,k,run,pt,hk,q⟩ := p_exit (i := i) sites pc (k8 ▸ m1) (k8 ▸ m2) hi h.regs cur
    rw [S54F.Row.walkM]
    have pm := put_mono l (show i ≤ i+1 by omega)
    refine (SimRun.of_steps_val (fun _ : Nat => z) run).conseq (by simp only [cost,Nat.add_zero,Nat.mul_zero,Nat.zero_add]; omega) ?_
    rintro u a k' ⟨rfl,rfl,rfl⟩ _
    refine ⟨by rw [pt,k4],nrKeep h.regs q.regs (by decide),q.retain sp hc.le g,q.move,?_,?_⟩
    · intro j hj
      obtain rfl : j = 0 := by omega
      exact q.point
    · simp only [cost,ExecCost.mk.injEq,Nat.add_zero,Nat.mul_zero,Nat.zero_add]
      exact ⟨by omega,by omega,trivial,trivial⟩
  | succ n ih =>
    rw [resume_walk] at h
    obtain ⟨t,k,run,pt,hk,q⟩ := p_call sites h.pc (k8 ▸ m1) (k8 ▸ m2) (by omega : i < limit l) h.regs cur
    have gt := q.retain sp hc.le g
    have one := body_step l (tabBounds l) body hlo hc height gt.bufs (advance_walk q pt h)
    have mid {u : MachineState} (f : WalkFrame l c t u) :
        GenAt l tree lf src dst x c v u ∧ Move l dst (i+1) (i+1) t u :=
      ⟨retain sp hc.le gt (f.1.mono (by decide))
        (f.mem.mono (fun _ ha _ hr => ha _ (List.mem_cons_of_mem _ hr))) (BuffersBase.keep (tabBounds l) gt.bufs f) f.padding,
       move_same sp q.cursor (by omega) f.1
        (f.mem.mono (fun _ ha _ hr => ha _ (List.mem_cons_of_mem _ hr)))⟩
    have reg8 {u : MachineState} (f : WalkFrame l c t u) : u.getReg .x8 = K :=
      (f.1 .x8 (by decide)).trans ((q.regs .x8 (by decide)).trans k8)
    have reg4 {u : MachineState} (f : WalkFrame l c t u) : u.getReg .x4 = R :=
      (f.1 .x4 (by decide)).trans ((q.regs .x4 (by decide)).trans k4)
    have endEq : i+1+n+1 = i+(n+1)+1 := by omega
    have mono := put_mono l (show i+1 ≤ i+1+n+1 by omega)
    rw [S54F.Row.walkM]
    refine ((SimRun.steps_then run one).bind (fun u ans _ hu _ =>
      simMapBind (ih (st := st+1) (i := i+1) (by omega) (by omega)
        (mid hu.choose_spec.1.2.1).1 (mid hu.choose_spec.1.2.1).2.cursor (reg8 hu.choose_spec.1.2.1)
        (reg4 hu.choose_spec.1.2.1) hu.choose_spec.1.1)
        (fun a j => if j = st then z else a j))).conseq
        (by simp only [cost,Nat.mul_succ,endEq] at mono ⊢; omega) ?_
    rintro y _ k' ⟨u,ans,_,_,⟨_,⟨_,f,rfl⟩,_,rfl⟩,_,⟨a,⟨py,ny,gy,m,pts,rfl⟩,rfl⟩,_,rfl⟩ _
    have mu := (mid f).2
    rw [← endEq]
    refine ⟨py,by simpa only [if_neg (show (row91 l).top c ≠ st by omega)] using ny,gy,(q.move.trans mu).trans m,?_,?_⟩
    · rintro (_|j) hj
      · simp only [Nat.add_zero,if_true]
        exact (mu.trans m).keep i (by omega) z q.point
      · dsimp only
        rw [if_neg (by omega),show i+j.succ = i+1+j by omega,show st+j.succ = st+1+j by omega]
        exact pts j (by omega)
    · simp only [cost,ExecCost.add,Nat.mul_succ,endEq,ExecCost.mk.injEq] at mono ⊢
      omega

/-! ### Ordinary leaves: `T` returns at once. -/

def ordCost (l : Fin 4) (c n : Nat) : ExecCost :=
  let p := plainAt l c
  ⟨(stepsPer p+4)*n+exitJump l c+4,(cyclesPer p+4)*n+exitJump l c+4,n,n⟩

theorem o_call (sites : Sites image) (pc : s.pc = walkPC l c true) (m1 : s.getReg .x8 &&& 544#64 = 0#64) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = wbase l c ∧ RegsPreserved [.x6,.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,su,pu,u7,ru,mu⟩ := w_call sites pc
  obtain ⟨t,st,pt,rt,mt⟩ := t_skip sites pu (by rw [ru .x8 (by decide)]; exact m1)
  refine ⟨t,su.trans st,?_,ru.trans rt (by decide) (by decide),fun a => (mt a).trans (mu a)⟩
  rw [pt,u7]; unfold wbase walkPC; cases plainAt l c <;> decide

theorem o_exit (sites : Sites image) (pc : s.pc = exitPC (wbase l c) (plainAt l c))
    (m1 : s.getReg .x8 &&& 544#64 = 0#64) :
    ∃ t, Steps image s (exitJump l c + 4) (exitJump l c + 4) t ∧ t.pc = s.getReg .x4 &&& ~~~1#64 ∧
      RegsPreserved [.x6,.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,su,pu,u7,ru,mu⟩ := w_exit sites pc
  obtain ⟨t,st,pt,rt,mt⟩ := t_skip sites pu (by rw [ru .x8 (by decide)]; exact m1)
  exact ⟨t,su.trans st,by rw [pt,u7],ru.trans rt (by decide) (by decide),fun a => (mt a).trans (mu a)⟩

theorem ord_advance {tab : Nat} {B : Word} (r : RegsPreserved [.x6,.x7] s t) (pc : t.pc = B)
    (h : WalkAtBase tab (walkPC l c true) l lf c st (n+1) z s) :
    WalkAtBase tab B l lf c st (n+1) z t := by
  refine ⟨pc,nrKeep h.regs r (by decide),(r _ (by decide)).trans h.x5,
    (r _ (by decide)).trans h.x11,(r _ (by decide)).trans h.x12,
    (r _ (by decide)).trans h.x13,(r _ (by decide)).trans h.x16,
    (r _ (by decide)).trans h.x25,(r _ (by decide)).trans h.x27,?_⟩
  rw [r .x10 (by decide),r .x17 (by decide)]
  exact h.src

theorem ord_walk {tab : Nat} (valid : Site tab l) (sites : Sites image) (m1 : K &&& 544#64 = 0#64)
    (hlo : lf < 1024) (hc : c < (row91 l).size) (n st : Nat) (height : st + n = (row91 l).top c)
    (k8 : s.getReg .x8 = K) (k4 : s.getReg .x4 = R)
    (b : BuffersBase tab l tree c v s) (h : WalkAtBase tab (resumePC (wbase l c) (some true) n) l lf c st n z s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c n st z) (ordCost l c n).steps
      fun t w k => t.pc = R &&& ~~~1#64 ∧ NodeRegs t .x28 .x29 .x30 (w ((row91 l).top c)) ∧
        WalkFrame l c s t ∧ k = ordCost l c n := by
  have body := w_body (l := l) (c := c) sites
  induction n generalizing st s z with
  | zero =>
    have pc : s.pc = exitPC (wbase l c) (plainAt l c) := by
      rw [h.pc]; unfold loopPC resumePC
      rw [if_pos rfl,if_pos rfl]
    obtain ⟨t,run,pt,rt,mt⟩ := o_exit sites pc (k8 ▸ m1)
    rw [S54F.Row.walkM]
    refine (SimRun.of_steps_val (fun _ : Nat => z) run).conseq (by simp [ordCost]) ?_
    rintro u a k' ⟨rfl,rfl,rfl⟩ _
    refine ⟨by rw [pt,k4],nrKeep h.regs rt (by decide),⟨rt.mono (by decide),fun a _ => mt a⟩,?_⟩
    simp [ordCost]
  | succ n ih =>
    rw [resume_walk] at h
    obtain ⟨u,su,pu,ru,mu⟩ := o_call sites h.pc (k8 ▸ m1)
    have fu : WalkFrame l c s u := ⟨ru.mono (by decide),fun a _ => mu a⟩
    have hu := ord_advance ru pu h
    have reg8 {w : MachineState} (f : WalkFrame l c u w) : w.getReg .x8 = K :=
      (f.1 .x8 (by decide)).trans ((ru .x8 (by decide)).trans k8)
    have reg4 {w : MachineState} (f : WalkFrame l c u w) : w.getReg .x4 = R :=
      (f.1 .x4 (by decide)).trans ((ru .x4 (by decide)).trans k4)
    rw [S54F.Row.walkM]
    refine ((SimRun.steps_then su (body_step l valid body hlo hc height (b.keep valid fu) hu)).bind
      (fun t a _ ht _ => simMapBind (ih (st+1) (by omega) (reg8 ht.choose_spec.1.2.1) (reg4 ht.choose_spec.1.2.1)
        ((b.keep valid fu).keep valid ht.choose_spec.1.2.1) ht.choose_spec.1.1)
        (fun w i => if i = st then z else w i))).conseq (by simp only [ordCost]; rw [Nat.mul_succ]; omega) ?_
    rintro y _ k ⟨t,a,_,_,⟨_,⟨_,f1,rfl⟩,_,rfl⟩,_,⟨w,⟨py,ny,f2,rfl⟩,rfl⟩,_,rfl⟩ _
    simp only [if_neg (show (row91 l).top c ≠ st by omega)]
    refine ⟨py,ny,(fu.trans f1).trans f2,?_⟩
    simp only [ordCost,ExecCost.add,Nat.mul_succ,ExecCost.mk.injEq]
    refine ⟨by omega,by omega,by omega,by omega⟩

end Trace.Compact
end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine

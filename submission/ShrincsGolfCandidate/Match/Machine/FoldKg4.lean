-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version.
-- Modified 2026-12-18 (Yukon, keygen fs): the keygen fold set-up builds x12 and x22 from x26 and x19 with one addi each; keygen PCs from 0x15ac on move down by 8 (-8 B).
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Added 2026-12-17 (Yukon, keygen v4): the keygen chain calls run in three counted loops; x14 walks the pair words, x15 counts the passes and x9 walks the roots.
import ShrincsGolfCandidate.Match.Machine.FoldKg3

/-! Keygen-only generation body with the chain calls in counted loops.

The two shared headers of `FoldKg3` are unchanged. The 22 calls become three loops:
- six passes over the plain pairs, an even and an odd member each, then chain 12 alone;
- three passes over the absorbing pairs;
- three passes over the roots.

`x14` points at the current pair word and steps by 72 after each odd member. `x15` counts the
passes. Each root stores through `x9` and steps it by 24, so `x9` holds the next leaf's output
when the leaf is done. `fix4` puts back the values `GenAtBase` expects, so its lemmas apply
unchanged. -/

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

variable {image : Image} {base : Word} {tab : Nat}

/-! ### Chain invariant -/

def fix4 (src lf dst : Nat) (s : MachineState) : MachineState :=
  (((fix3 src lf s).setReg .x9 (BitVec.ofNat 64 dst)).setReg .x14 0#64).setReg .x15 0#64

theorem fix4_reg {src lf dst : Nat} {s : MachineState} {r : Reg} (h9 : r ≠ .x9) (h14 : r ≠ .x14)
    (h15 : r ≠ .x15) (h21 : r ≠ .x21) (h24 : r ≠ .x24) :
    (fix4 src lf dst s).getReg r = s.getReg r := by
  unfold fix4
  rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h15),
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h14),
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h9),fix3_reg h21 h24]

/-- `GenAtBase` reads eleven registers and memory. -/
theorem GenAtBase.congr4 {l : Fin 4} {tree lf src dst c : Nat} {x : S54F.Sends}
    {v : S54F.Table} {s t : MachineState} (g : GenAtBase tab l tree lf src dst x c v s)
    (hr : ∀ r ∈ ([.x5,.x9,.x11,.x12,.x21,.x22,.x23,.x24,.x25,.x26,.x27] : List Reg),
      t.getReg r = s.getReg r) (m : ∀ a, t.getMem a = s.getMem a) :
    GenAtBase tab l tree lf src dst x c v t := by
  have node (a : Word) (y : Node) (h : NodeAt s a y) : NodeAt t a y := by
    unfold NodeAt at *
    rw [m,m,m]; exact h
  exact ⟨fun i hi => node _ _ (g.inputs i hi),bufs_mem g.bufs m,
    fun i hi => (m _).trans (g.zeros i hi),fun i hi => node _ _ (g.outs i hi),
    (hr _ (by decide)).trans g.x5,(hr _ (by decide)).trans g.x9,(hr _ (by decide)).trans g.x11,
    (hr _ (by decide)).trans g.x12,(hr _ (by decide)).trans g.x21,(hr _ (by decide)).trans g.x22,
    (hr _ (by decide)).trans g.x23,(hr _ (by decide)).trans g.x24,(hr _ (by decide)).trans g.x25,
    (hr _ (by decide)).trans g.x26,(hr _ (by decide)).trans g.x27⟩

/-- Passes left in the current loop when chain `c` starts. -/
def cnt4 (c : Nat) : Nat :=
  if c < 12 then 6 - c/2 else if c < 13 then 0 else if c < 19 then 3 - (c-13)/2 else 22 - c

structure At4 (tab tree lf src dst : Nat) (x : S54F.Sends) (c : Nat) (v : S54F.Table)
    (s : MachineState) : Prop where
  gen : GenAtBase tab 3 tree lf src dst x c v (fix4 src lf dst s)
  x9 : s.getReg .x9 = BitVec.ofNat 64 (dst+24*(c-19))
  x14 : c < 19 → s.getReg .x14 = BitVec.ofNat 64 (pairA (pairIndex (row91 3) c))
  x15 : s.getReg .x15 = BitVec.ofNat 64 (cnt4 c)
  x21 : s.getReg .x21 = BitVec.ofNat 64 (src+24*c)
  x24 : s.getReg .x24 = packHdr0 0 KIND_F_HT 3 lf c 0 0
  x31 : s.getReg .x31 = 0x10000000#64
  x17 : (row91 3).plain ≤ c → s.getReg .x17 + 340#64 = pointerBase tab 3 c 42

/-- An absorbing chain leaves the table pointer where the next one expects it. -/
theorem ptr_step {c : Nat} (hc : (row91 3).plain ≤ c) :
    pointerBase tab 3 c 0 + 340#64 = pointerBase tab 3 (c+1) 42 := by
  unfold pointerBase tabOffset
  rw [plain3,show htW ((3 : Fin 4) : Nat)*4 = 172 from rfl,
    show (340#64 : Word) = BitVec.ofNat 64 340 from rfl,bv_ofNat_add]
  refine congrArg (BitVec.ofNat 64) ?_
  rw [plain3] at hc
  have : c + 1 - 13 = c - 13 + 1 := by omega
  rw [this]
  ring

/-! ### Code -/

def kgLeaf4 : Word := 0x1604#64
def kgTarget4 (p : Bool) : Word := if p then 0x16d0#64 else 0x173c#64

/-- `addi x14,x22,0 ; addi x15,x0,6` -/
def setup4 : List (BitVec 32) := [0x000b0713#32,0x00600793#32]
/-- Even member: the low node and the high bit, through `x14`. -/
def evenCode : List (BitVec 32) := [0x03c73423#32,0x03d73823#32,0x029f1f13#32,0x01e73023#32]
/-- Odd member: the low node, the high bit merged into the pair word, then the next pair. -/
def oddCode : List (BitVec 32) :=
  [0x03c73c23#32,0x05d73023#32,0x02af1f13#32,0x00073303#32,0x006f6f33#32,0x01e73023#32,
   0x04870713#32]
/-- A root through `x9`, then the next root. -/
def rootCode4 : List (BitVec 32) := [0x01c4b023#32,0x01d4b423#32,0x01e4b823#32,0x01848493#32]
/-- After chain 12: the next pair, the table pointer and the count of absorbing pairs. -/
def midCode : List (BitVec 32) := [0x04870713#32,0xf54b8893#32,0x00300793#32]
/-- `addi x15,x15,-1` -/
def decW : BitVec 32 := 0xfff78793#32
/-- `addi x15,x0,3` -/
def set3W : BitVec 32 := 0x00300793#32
/-- `bne x15,x0,-56` -/
def bnePair : BitVec 32 := 0xfc0794e3#32
/-- `bne x15,x0,-24` -/
def bneRoot : BitVec 32 := 0xfe0794e3#32

def kgSite4 (c : Nat) : Word :=
  if c < 12 then (if c % 2 = 0 then 0x160c#64 else 0x1620#64)
  else if c = 12 then 0x1648#64
  else if c < 19 then (if c % 2 = 1 then 0x1668#64 else 0x167c#64)
  else 0x16a8#64
def kgDelta4 (c : Nat) := (kgTarget4 (plainAt 3 c) - kgSite4 c).toNat % 2^21
def kgCall4 (c : Nat) := jalX4 (kgDelta4 c)

def leafCode4 : List (BitVec 32) :=
  setup4 ++ ([kgCall4 0] ++ evenCode ++ [kgCall4 1] ++ oddCode ++ [decW,bnePair]) ++
  ([kgCall4 12] ++ evenCode ++ midCode) ++
  ([kgCall4 13] ++ evenCode ++ [kgCall4 14] ++ oddCode ++ [decW,bnePair]) ++ [set3W] ++
  ([kgCall4 19] ++ rootCode4 ++ [decW,bneRoot])

/-- Word index of chain `c`'s call in `leafCode4`. -/
def idx4 (c : Nat) : Nat :=
  if c < 12 then (if c % 2 = 0 then 2 else 7) else if c = 12 then 17
  else if c < 19 then (if c % 2 = 1 then 25 else 30) else 41

def KgCallOK4 (c : Nat) : Prop :=
  isCallX4 (kgCall4 c) (BitVec.ofNat 21 (kgDelta4 c)) = true ∧
  kgSite4 c + signExtend21 (BitVec.ofNat 21 (kgDelta4 c)) = kgTarget4 (plainAt 3 c) ∧
  (kgSite4 c + 4#64) &&& ~~~1#64 = kgSite4 c + 4#64 ∧
  (leafCode4.drop (idx4 c)).take 1 = [kgCall4 c] ∧
  kgLeaf4 + BitVec.ofNat 64 (4*idx4 c) = kgSite4 c ∧ idx4 c + 1 ≤ leafCode4.length

instance (c : Nat) : Decidable (KgCallOK4 c) := by unfold KgCallOK4; infer_instance

structure KgHdrs4 (im : Image) : Prop where
  body : ∀ p : Bool, CodeAt im (kgTarget4 p) (kgHdr p)

/-! ### Small steps -/

/-! ### The call and the header -/

/-! ### End blocks -/

shrincs_block evenBlk := symRun {} evenCode 0x1000#64 4
shrincs_block oddBlk := symRun {} oddCode 0x1000#64 7
shrincs_block rootBlk := symRun {} rootCode4 0x1000#64 4
shrincs_block loopP1 := symRun {} [decW,bnePair] 0x1640#64 2
shrincs_block loopP2 := symRun {} [decW,bnePair] 0x169c#64 2
shrincs_block loopP3 := symRun {} [decW,bneRoot] 0x16bc#64 2
shrincs_block midBlk := symRun {} midCode 0x165c#64 3
shrincs_block set3Blk := symRun {} [set3W] 0x16a4#64 1
shrincs_block setupBlk := symRun {} setup4 0x1604#64 2

theorem even_run {u : MachineState} {x : Node} {i : Nat} (hi : i < 10)
    (link : CodeAt image base evenCode) (pc : u.pc = base)
    (x14 : u.getReg .x14 = BitVec.ofNat 64 (pairA i)) (nd : NodeRegs u .x28 .x29 .x30 x) :
    ∃ t, Steps image u 4 4 t ∧ t.pc = base + 16#64 ∧ RegsPreserved [.x30] u t ∧
      PairWrite u t i 0 x := by
  have a40 : BitVec.ofNat 64 (pairA i) + 40#64 = BitVec.ofNat 64 (pairA i+40) := bv_ofNat_add _ _
  have a48 : BitVec.ofNat 64 (pairA i) + 48#64 = BitVec.ofNat 64 (pairA i+48) := bv_ofNat_add _ _
  have run := symRun_reloc evenBlk rfl link u pc (by
    simp only [Result.obligs,evenBlk.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x14,a40,a48,
      BitVec.add_zero]
    unfold pairA
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  refine ⟨_,run,bv_reloc_eq base _ _ rfl,SymState.regsPreserved rfl u _,?_,?_,?_⟩
  · intro a ha hb hd
    rw [SymState.toState_getMem]
    apply memEval_eq_of_ne
    simp only [evenBlk.res,List.forall_mem_cons,Addr.eval,E.eval,x14,a40,a48,BitVec.add_zero,
      List.not_mem_nil,false_implies,implies_true,and_true]
    unfold pairA at *
    repeat' constructor
    all_goals intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  · rw [lowAt,show pairA i+40+16*0+8=pairA i+48 by omega,show pairA i+40+16*0=pairA i+40 by omega]
    simp only [SymState.toState_getMem,evenBlk.res,memEval,Addr.eval,E.eval,x14,a40,a48,
      BitVec.add_zero,nodeLo0,nd.1,nd.2.1,if_true]
    unfold pairA
    repeat' rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
    exact ⟨rfl,rfl⟩
  · simp only [SymState.toState_getMem,evenBlk.res,memEval,Addr.eval,E.eval,x14,a40,a48,
      BitVec.add_zero,if_true,BinOp.eval,nd.2.2,↓reduceIte]
    rfl

theorem odd_run {u : MachineState} {x : Node} {i : Nat} (hi : i < 10)
    (link : CodeAt image base oddCode) (pc : u.pc = base)
    (x14 : u.getReg .x14 = BitVec.ofNat 64 (pairA i)) (nd : NodeRegs u .x28 .x29 .x30 x) :
    ∃ t, Steps image u 7 7 t ∧ t.pc = base + 28#64 ∧ RegsPreserved [.x6,.x14,.x30] u t ∧
      t.getReg .x14 = BitVec.ofNat 64 (pairA (i+1)) ∧ PairWrite u t i 1 x := by
  have a56 : BitVec.ofNat 64 (pairA i) + 56#64 = BitVec.ofNat 64 (pairA i+56) := bv_ofNat_add _ _
  have a64 : BitVec.ofNat 64 (pairA i) + 64#64 = BitVec.ofNat 64 (pairA i+64) := bv_ofNat_add _ _
  have run := symRun_reloc oddBlk rfl link u pc (by
    simp only [Result.obligs,oddBlk.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x14,a56,a64,
      BitVec.add_zero]
    unfold pairA
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  refine ⟨_,run,bv_reloc_eq base _ _ rfl,SymState.regsPreserved rfl u _,?_,?_,?_,?_⟩
  · simp only [SymState.toState_getReg,oddBlk.res,RegFile.get,E.eval,BinOp.eval,x14]
    rw [show (72#64 : Word) = BitVec.ofNat 64 72 from rfl,bv_ofNat_add]
    unfold pairA
    exact congrArg (BitVec.ofNat 64) (by ring)
  · intro a ha hb hd
    rw [SymState.toState_getMem]
    apply memEval_eq_of_ne
    simp only [oddBlk.res,List.forall_mem_cons,Addr.eval,E.eval,x14,a56,a64,BitVec.add_zero,
      List.not_mem_nil,false_implies,implies_true,and_true]
    unfold pairA at *
    repeat' constructor
    all_goals intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  · rw [lowAt,show pairA i+40+16*1+8=pairA i+64 by omega,show pairA i+40+16*1=pairA i+56 by omega]
    simp only [SymState.toState_getMem,oddBlk.res,memEval,Addr.eval,E.eval,x14,a56,a64,
      BitVec.add_zero,nodeLo0,nd.1,nd.2.1,if_true]
    unfold pairA
    repeat' rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
    exact ⟨rfl,rfl⟩
  · simp only [SymState.toState_getMem,oddBlk.res,memEval,Addr.eval,E.eval,x14,a56,a64,
      BitVec.add_zero,if_true,BinOp.eval,nd.2.2,Nat.one_ne_zero,↓reduceIte]
    rfl

theorem root_run {u : MachineState} {x : Node} {src dst i : Nat} (space : Space src dst)
    (hi : i < 3) (link : CodeAt image base rootCode4) (pc : u.pc = base)
    (x9 : u.getReg .x9 = BitVec.ofNat 64 (dst+24*i)) (nd : NodeRegs u .x28 .x29 .x30 x) :
    ∃ t, Steps image u 4 4 t ∧ t.pc = base + 16#64 ∧ RegsPreserved [.x9] u t ∧
      t.getReg .x9 = BitVec.ofNat 64 (dst+24*(i+1)) ∧ RootWrite dst u t i x := by
  have := space.dst8
  have := space.dstHi
  have a8 : BitVec.ofNat 64 (dst+24*i) + 8#64 = BitVec.ofNat 64 (dst+24*i+8) := bv_ofNat_add _ _
  have a16 : BitVec.ofNat 64 (dst+24*i) + 16#64 = BitVec.ofNat 64 (dst+24*i+16) :=
    bv_ofNat_add _ _
  have run := symRun_reloc rootBlk rfl link u pc (by
    simp only [Result.obligs,rootBlk.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x9,a8,a16,
      BitVec.add_zero]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  refine ⟨_,run,bv_reloc_eq base _ _ rfl,SymState.regsPreserved rfl u _,?_,?_,?_⟩
  · simp only [SymState.toState_getReg,rootBlk.res,RegFile.get,E.eval,BinOp.eval,x9]
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl,bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by ring)
  · intro a ha
    rw [SymState.toState_getMem]
    apply memEval_eq_of_ne
    simp only [rootBlk.res,List.forall_mem_cons,Addr.eval,E.eval,x9,a8,a16,BitVec.add_zero,
      List.not_mem_nil,false_implies,implies_true,and_true]
    repeat' constructor
    all_goals intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  · rw [NodeAt,a8,a16]
    simp only [SymState.toState_getMem,rootBlk.res,memEval,Addr.eval,E.eval,x9,a8,a16,
      BitVec.add_zero,nd.1,nd.2.1,nd.2.2,if_true]
    repeat' rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
    exact ⟨rfl,rfl,trivial⟩

theorem PairWrite.mem_eq {u t t' : MachineState} {i h : Nat} {x : Node} (p : PairWrite u t i h x)
    (m : ∀ a, t'.getMem a = t.getMem a) : PairWrite u t' i h x :=
  ⟨fun a h1 h2 h3 => (m a).trans (p.mem a h1 h2 h3),by unfold lowAt; rw [m,m]; exact p.low,
    by rw [m]; exact p.bits⟩

theorem RootWrite.mem_eq {dst : Nat} {u t t' : MachineState} {i : Nat} {x : Node}
    (p : RootWrite dst u t i x) (m : ∀ a, t'.getMem a = t.getMem a) : RootWrite dst u t' i x :=
  ⟨fun a h => (m a).trans (p.mem a h),by unfold NodeAt; rw [m,m,m]; exact p.node⟩

/-! ### What each end block does -/

/-! ### Chains, the loops and the whole body -/

end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine

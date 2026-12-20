-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version.
-- Modified 2026-12-18 (Yukon, keygen fs): the keygen fold set-up builds x12 and x22 from x26 and x19 with one addi each; keygen PCs from 0x15ac on move down by 8 (-8 B).
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Added 2026-12-17 (Yukon, keygen v5): the plain and absorbing pair loops of the keygen leaf merge into one; the calls go through x8 and the loops stop at an end pointer in x15.
import ShrincsGolfCandidate.Match.Machine.FoldKg4
/-! Keygen-only generation body with one loop over the pairs.
The two shared headers of `FoldKg3` and the stores of `FoldKg4` are unchanged.
- `auipc x8,0` keeps the address of the loop entry. Every chain call is `jalr x4,0x94(x8)`.
  After chain 12, `x8` moves by the distance between the two headers, so the same loop then
  calls the absorbing header.
- `x15` holds the end of the current run of pairs or roots. The loops stop when `x14` (pairs)
  or `x9` (roots) reaches it, so no count is kept.
- When the pair loop stops, bit 8 of `x14` tells the end of the plain pairs (`0x37b0`, on to
  chain 12) from the end of the absorbing pairs (`0x38d0`, on to the roots).
`fix5` puts back the values `GenAtBase` expects, so its lemmas apply unchanged. -/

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


def fix5 (src lf dst : Nat) (s : MachineState) : MachineState :=
  (fix4 src lf dst s).setReg .x8 0#64

theorem fix5_reg {src lf dst : Nat} {s : MachineState} {r : Reg} (h8 : r ≠ .x8) (h9 : r ≠ .x9)
    (h14 : r ≠ .x14) (h15 : r ≠ .x15) (h21 : r ≠ .x21) (h24 : r ≠ .x24) :
    (fix5 src lf dst s).getReg r = s.getReg r := by
  unfold fix5
  rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h8),fix4_reg h9 h14 h15 h21 h24]

/-- Registers outside `clob` agree after `fix5` on both sides. -/
theorem fix5_regs {src lf dst : Nat} {s t : MachineState} {clob : List Reg}
    (h : RegsPreserved (.x8 :: .x9 :: .x14 :: .x15 :: .x21 :: .x24 :: clob) s t) :
    RegsPreserved clob (fix5 src lf dst s) (fix5 src lf dst t) := by
  intro r hr
  by_cases e8 : r = .x8
  · subst e8; rfl
  by_cases e9 : r = .x9
  · subst e9; rfl
  by_cases e14 : r = .x14
  · subst e14; rfl
  by_cases e15 : r = .x15
  · subst e15; rfl
  by_cases e21 : r = .x21
  · subst e21; rfl
  by_cases e24 : r = .x24
  · subst e24; rfl
  rw [fix5_reg e8 e9 e14 e15 e21 e24,fix5_reg e8 e9 e14 e15 e21 e24]
  exact h r (by simp [e8,e9,e14,e15,e21,e24,hr])

theorem fix5_setReg {src lf dst : Nat} {s : MachineState} {q : Reg} (a : Word) (r : Reg)
    (hr : r ≠ q) : (fix5 src lf dst (s.setReg q a)).getReg r = (fix5 src lf dst s).getReg r := by
  by_cases e8 : r = .x8
  · subst e8; rfl
  by_cases e9 : r = .x9
  · subst e9; rfl
  by_cases e14 : r = .x14
  · subst e14; rfl
  by_cases e15 : r = .x15
  · subst e15; rfl
  by_cases e21 : r = .x21
  · subst e21; rfl
  by_cases e24 : r = .x24
  · subst e24; rfl
  rw [fix5_reg e8 e9 e14 e15 e21 e24,fix5_reg e8 e9 e14 e15 e21 e24,
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]

/-- The x8 call base while chain `c` runs: `jalr x4,0x94(x8)` reaches the plain header up to chain 12,
then the absorbing one. -/
def kgBase5 (c : Nat) : Word := if c < 13 then 0x160c#64 else 0x1678#64

/-- Where the current loop stops: the end of the plain pairs, of the absorbing pairs, or of the
leaf's three roots. -/
def kgEnd5 (dst c : Nat) : Word :=
  if c < 13 then 0x37b0#64 else if c < 19 then 0x38d0#64 else BitVec.ofNat 64 (dst+72)

structure At5 (tab tree lf src dst : Nat) (x : S54F.Sends) (c : Nat) (v : S54F.Table)
    (s : MachineState) : Prop where
  gen : GenAtBase tab 3 tree lf src dst x c v (fix5 src lf dst s)
  x8 : s.getReg .x8 = kgBase5 c
  x9 : s.getReg .x9 = BitVec.ofNat 64 (dst+24*(c-19))
  x14 : c < 19 → s.getReg .x14 = BitVec.ofNat 64 (pairA (pairIndex (row91 3) c))
  x15 : s.getReg .x15 = kgEnd5 dst c
  x21 : s.getReg .x21 = BitVec.ofNat 64 (src+24*c)
  x24 : s.getReg .x24 = packHdr0 0 KIND_F_HT 3 lf c 0 0
  x31 : s.getReg .x31 = 0x10000000#64
  x17 : (row91 3).plain ≤ c → s.getReg .x17 + 340#64 = pointerBase tab 3 c 42

/-! ### Code -/

def kgLeaf5 : Word := 0x1604#64
def kgTarget5 (p : Bool) : Word := if p then 0x16a0#64 else 0x170c#64

/-- `addi x14,x22,0 ; addi x15,x22,432 ; auipc x8,0` -/
def setup5 : List (BitVec 32) := [0x000b0713#32,0x1b0b0793#32,0x00000417#32]
/-- `jalr x4,0x94(x8)` -/
def callW5 : BitVec 32 := 0x09440267#32
/-- `bne x14,x15,-52` -/
def bnePair5 : BitVec 32 := 0xfcf716e3#32
/-- `andi x6,x14,256 ; beq x6,x0,44` -/
def pick5 : List (BitVec 32) := [0x10077313#32,0x02030663#32]
/-- After chain 12: the next pair, the table pointer, the end of the absorbing pairs, the
absorbing header, back to the loop. -/
def midCode5 : List (BitVec 32) :=
  [0x04870713#32,0xf54b8893#32,0x2d0b0793#32,0x06c40413#32,0xf9dff06f#32]
/-- `addi x15,x9,72` -/
def rootEnd5 : BitVec 32 := 0x04848793#32
/-- `bne x9,x15,-20` -/
def bneRoot5 : BitVec 32 := 0xfef496e3#32

def kgSite5 (c : Nat) : Word :=
  if c < 12 then (if c % 2 = 0 then 0x1610#64 else 0x1624#64)
  else if c = 12 then 0x1650#64
  else if c < 19 then (if c % 2 = 1 then 0x1610#64 else 0x1624#64)
  else 0x167c#64
def kgStart5 (c : Nat) : Word := if c < 22 then kgSite5 c else 0x1694#64

def leafCode5 : List (BitVec 32) :=
  setup5 ++ ([callW5] ++ evenCode ++ [callW5] ++ oddCode ++ [bnePair5]) ++ pick5 ++
  ([callW5] ++ evenCode ++ midCode5) ++ [rootEnd5] ++ ([callW5] ++ rootCode4 ++ [bneRoot5])

/-- Word index of chain `c`'s call in `leafCode5`. -/
def idx5 (c : Nat) : Nat :=
  if c < 12 then (if c % 2 = 0 then 3 else 8) else if c = 12 then 19
  else if c < 19 then (if c % 2 = 1 then 3 else 8) else 30

def KgCallOK5 (c : Nat) : Prop :=
  (kgBase5 c + signExtend12 148#12) &&& ~~~1#64 = kgTarget5 (plainAt 3 c) ∧
  (kgSite5 c + 4#64) &&& ~~~1#64 = kgSite5 c + 4#64 ∧
  (leafCode5.drop (idx5 c)).take 1 = [callW5] ∧
  kgLeaf5 + BitVec.ofNat 64 (4*idx5 c) = kgSite5 c ∧ idx5 c + 1 ≤ leafCode5.length

instance (c : Nat) : Decidable (KgCallOK5 c) := by unfold KgCallOK5; infer_instance

structure KgHdrs5 (im : Image) : Prop where
  body : ∀ p : Bool, CodeAt im (kgTarget5 p) (kgHdr p)

/-! ### Small steps -/

/-! ### The call and the header -/

/-! ### Loop blocks -/

shrincs_block pairLoop5 := symRun {} [bnePair5] 0x1644#64 1
shrincs_block pickBlk5 := symRun {} pick5 0x1648#64 2
shrincs_block midBlk5 := symRun {} midCode5 0x1664#64 5
shrincs_block rootEndBlk5 := symRun {} [rootEnd5] 0x1678#64 1
shrincs_block rootLoop5 := symRun {} [bneRoot5] 0x1690#64 1
shrincs_block setupBlk5 := symRun {} setup5 0x1604#64 3

/-- `bne x14,x15,-52` after an odd member: back to the loop until the run of pairs is done. -/
theorem pair_loop5 (hcode : CodeAt image 0x1644#64 [bnePair5]) {y : MachineState}
    (hp : y.pc = 0x1644#64) {a b : Nat} (ha : a < 2^64) (hb : b < 2^64)
    (x14 : y.getReg .x14 = BitVec.ofNat 64 a) (x15 : y.getReg .x15 = BitVec.ofNat 64 b) :
    ∃ t, Steps image y 1 1 t ∧ t.pc = (if a = b then 0x1648#64 else 0x1610#64) ∧
      RegsPreserved [] y t ∧ ∀ m, t.getMem m = y.getMem m := by
  refine ⟨_,symRun_sound pairLoop5 hcode y hp trivial,?_,SymState.regsPreserved rfl y _,
    SymState.memEq_of_nil rfl y _⟩
  simp only [Result.toState,SymState.toState_pc,pairLoop5.res,E.eval,CmpOp.eval,x14,x15]
  by_cases e : a = b
  · subst e; simp
  · rw [if_neg e,if_pos (bne_iff_ne.mpr (ofNat_ne ha hb e))]

/-- `andi x6,x14,256 ; beq x6,x0,44`: chain 12 after the plain pairs, the roots after the
absorbing ones. -/
theorem pick5_run (hcode : CodeAt image 0x1648#64 pick5) {y : MachineState}
    (hp : y.pc = 0x1648#64) :
    ∃ t, Steps image y 2 2 t ∧
      t.pc = (if y.getReg .x14 &&& 256#64 = 0#64 then 0x1678#64 else 0x1650#64) ∧
      RegsPreserved [.x6] y t ∧ ∀ m, t.getMem m = y.getMem m := by
  refine ⟨_,symRun_sound pickBlk5 hcode y hp trivial,?_,SymState.regsPreserved rfl y _,
    SymState.memEq_of_nil rfl y _⟩
  simp only [Result.toState,SymState.toState_pc,pickBlk5.res,E.eval,CmpOp.eval,BinOp.eval]
  by_cases e : y.getReg .x14 &&& 256#64 = 0#64 <;> simp [e]

/-- `bne x9,x15,-20` after a root: back until the three roots are stored. -/
theorem root_loop5 (hcode : CodeAt image 0x1690#64 [bneRoot5]) {y : MachineState}
    (hp : y.pc = 0x1690#64) {a b : Nat} (ha : a < 2^64) (hb : b < 2^64)
    (x9 : y.getReg .x9 = BitVec.ofNat 64 a) (x15 : y.getReg .x15 = BitVec.ofNat 64 b) :
    ∃ t, Steps image y 1 1 t ∧ t.pc = (if a = b then 0x1694#64 else 0x167c#64) ∧
      RegsPreserved [] y t ∧ ∀ m, t.getMem m = y.getMem m := by
  refine ⟨_,symRun_sound rootLoop5 hcode y hp trivial,?_,SymState.regsPreserved rfl y _,
    SymState.memEq_of_nil rfl y _⟩
  simp only [Result.toState,SymState.toState_pc,rootLoop5.res,E.eval,CmpOp.eval,x9,x15]
  by_cases e : a = b
  · subst e; simp
  · rw [if_neg e,if_pos (bne_iff_ne.mpr (ofNat_ne ha hb e))]

/-! ### What each end block does -/

theorem end5_plain {dst c : Nat} (h : c < 13) : kgEnd5 dst c = 0x37b0#64 := by
  unfold kgEnd5; rw [if_pos h]

theorem end5_abs {dst c : Nat} (h1 : 13 ≤ c) (h2 : c < 19) : kgEnd5 dst c = 0x38d0#64 := by
  unfold kgEnd5; rw [if_neg (by omega),if_pos h2]

theorem end5_root {dst c : Nat} (h : 19 ≤ c) : kgEnd5 dst c = BitVec.ofNat 64 (dst+72) := by
  unfold kgEnd5; rw [if_neg (by omega),if_neg (by omega)]

/-- Steps of chain `c`'s end block, from the return point to the next call. -/
def ext5 (c : Nat) : Nat :=
  if c < 12 then (if c % 2 = 0 then 4 else if c = 11 then 10 else 8) else if c = 12 then 9
  else if c < 19 then (if c % 2 = 1 then 4 else if c = 18 then 11 else 8) else 5

/-! ### Chains, the loop and the whole body -/

theorem start_site5 {c : Nat} (hc : c < 22) : kgStart5 c = kgSite5 c := by
  unfold kgStart5; rw [if_pos hc]

end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine

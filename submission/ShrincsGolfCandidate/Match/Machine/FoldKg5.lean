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

theorem leaf_length5 : leafCode5.length = 36 := by decide +kernel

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

theorem kg_checked5 (c : Nat) (hc : c < 22) : KgCallOK5 c := by
  have all : ∀ b : Fin 22, KgCallOK5 b.val := by decide +kernel
  exact all ⟨c,hc⟩

theorem sub_at5 (h : CodeAt image kgLeaf5 leafCode5) (i n : Nat) {pc : Word}
    {code : List (BitVec 32)}
    (e : (leafCode5.drop i).take n = code ∧ kgLeaf5 + BitVec.ofNat 64 (4*i) = pc ∧
      i + n ≤ leafCode5.length) :
    CodeAt image pc code := by
  obtain ⟨e1,e2,e3⟩ := e
  have := CodeAt.sub h i n e3
  rwa [e1,e2] at this

theorem call_at5 (h : CodeAt image kgLeaf5 leafCode5) (c : Nat) (hc : c < 22) :
    CodeAt image (kgSite5 c) [callW5] := by
  obtain ⟨_,_,e1,e2,e3⟩ := kg_checked5 c hc
  exact sub_at5 h (idx5 c) 1 ⟨e1,e2,e3⟩

structure KgHdrs5 (im : Image) : Prop where
  body : ∀ p : Bool, CodeAt im (kgTarget5 p) (kgHdr p)

/-! ### Small steps -/

private theorem call_step5 {a : MachineState}
    (hf : fetch image a = some (.base (.JALR .x4 .x8 148#12))) :
    Steps image a 1 1
      ((a.setReg .x4 (a.pc + 4#64)).setPC ((a.getReg .x8 + signExtend12 148#12) &&& ~~~1#64)) := by
  have hs : ordinaryStep a (.base (.JALR .x4 .x8 148#12)) =
      some ((a.setReg .x4 (a.pc + 4#64)).setPC ((a.getReg .x8 + signExtend12 148#12) &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem return_step5 {s : MachineState} (link : CodeAt image base kgRet)
    (h : s.pc = base) : Steps image s 1 1 (s.setPC (s.getReg .x4 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x4 0#12)) :=
    (CodeAt.fetch_at link 0 0x00020067#32 rfl s (by simpa using h)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x4 0#12)) =
      some (s.setPC (s.getReg .x4 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

private theorem call_regs5 (s : MachineState) (a p : Word) :
    RegsPreserved [.x4] s ((s.setReg .x4 a).setPC p) := by
  intro r h
  rw [MachineState.getReg_setPC]
  exact x4_regs s a r h

private theorem not_mem_of_sub5 {r : Reg} {l m : List Reg} (hl : ∀ q ∈ l, q ∈ m)
    (hr : r ∉ m) : r ∉ l := fun hm => hr (hl r hm)

/-! ### The call and the header -/

theorem begin_run5 {tree lf src dst c : Nat} {s : MachineState}
    {x : S54F.Sends} {v : S54F.Table} (space : Space src dst)
    (hc : c < (row91 3).size) (h : At5 tab tree lf src dst x c v s) (pc : s.pc = kgSite5 c)
    (call : CodeAt image (kgSite5 c) [callW5])
    (head : CodeAt image (kgTarget5 (plainAt 3 c)) (hdrHead (plainAt 3 c))) :
    ∃ t, Steps image s 9 9 t ∧
      WalkAtBase tab (next (kgTarget5 (plainAt 3 c)) (hdrHead (plainAt 3 c))) 3 lf c 0
        ((row91 3).top c) (x c) t ∧
      RegsPreserved (.x21 :: .x24 :: walkRegs) (s.setReg .x4 (kgSite5 c + 4#64)) t ∧
      t.getReg .x21 = BitVec.ofNat 64 (src+24*(c+1)) ∧
      t.getReg .x24 = packHdr0 0 KIND_F_HT 3 lf (c+1) 0 0 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have cl : c < 22 := hc
  have top : (row91 3).top c = 42 := by
    change 43 - (if c < 0 then 1 else 0) - 1 = 42
    rw [if_neg (by omega)]
  -- the call
  obtain ⟨tgt,_⟩ := kg_checked5 c cl
  have hf : fetch image s = some (.base (.JALR .x4 .x8 148#12)) :=
    (CodeAt.fetch_at call 0 callW5 rfl s (by rw [pc]; simp)).trans rfl
  have st2 := call_step5 hf
  rw [pc,h.x8,tgt] at st2
  generalize hu2 : (s.setReg .x4 (kgSite5 c + 4#64)).setPC (kgTarget5 (plainAt 3 c)) = u2 at st2
  have p2 : u2.pc = kgTarget5 (plainAt 3 c) := by rw [← hu2]; rfl
  have r2 : RegsPreserved [.x4] s u2 := by rw [← hu2]; exact call_regs5 s _ _
  have a2 : u2.getReg .x4 = kgSite5 c + 4#64 := by
    rw [← hu2,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)]
  have m2 : ∀ a, u2.getMem a = s.getMem a := by rw [← hu2]; exact fun _ => rfl
  have keep2 (r : Reg) (a : r ≠ .x4) : u2.getReg r = s.getReg r := r2 r (by simpa using a)
  have fx (r : Reg) (a8 : r ≠ .x8) (a9 : r ≠ .x9) (a14 : r ≠ .x14) (a15 : r ≠ .x15)
      (a21 : r ≠ .x21) (a24 : r ≠ .x24) : s.getReg r = (fix5 src lf dst s).getReg r :=
    (fix5_reg a8 a9 a14 a15 a21 a24).symm
  have x21 : u2.getReg .x21 = BitVec.ofNat 64 (src+24*c) := (keep2 _ (by decide)).trans h.x21
  have addr (a : Nat) : (location .x21 a).eval u2 = BitVec.ofNat 64 (src+24*c+a) := by
    change u2.getReg .x21 + _ = _
    rw [x21]; exact bv_ofNat_add _ _
  -- the header
  obtain ⟨sym3,ind3⟩ := hdr_checked (plainAt 3 c)
  have st3 := symRun_reloc sym3 ind3 head u2 p2 (by
    simp only [Result.obligs,hdrResult,Oblig.all,Oblig.holds,addr]
    have := space.src8
    have := space.srcHi
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  generalize hu3 : (hdrResult (plainAt 3 c)).st.toState u2
    ((hdrResult (plainAt 3 c)).pc.eval u2 + (kgTarget5 (plainAt 3 c)-0x1000#64)) = u3 at st3
  have p3 : u3.pc = next (kgTarget5 (plainAt 3 c)) (hdrHead (plainAt 3 c)) := by
    rw [← hu3,next,hdr_len]; exact bv_reloc_eq _ _ _ rfl
  have r3 : RegsPreserved [.x10,.x13,.x16,.x17,.x21,.x24,.x28,.x29,.x30] u2 u3 := by
    rw [← hu3]; unfold hdrResult
    split <;> exact SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, u3.getMem a = u2.getMem a := by rw [← hu3]; exact fun _ => rfl
  have k3 : u3.getReg .x16 = 42#64 := by
    rw [← hu3]
    simp only [SymState.toState_getReg,hdrResult,RegFile.get,RegFile.set]
    split <;> rfl
  have h13 : u3.getReg .x13 = u2.getReg .x24 := by
    rw [← hu3]
    simp only [SymState.toState_getReg,hdrResult,RegFile.get,RegFile.set]
    split <;> rfl
  have h21 : u3.getReg .x21 = u2.getReg .x21 + 24#64 := by
    rw [← hu3]
    simp only [SymState.toState_getReg,hdrResult,RegFile.get,RegFile.set]
    split <;> rfl
  have h24 : u3.getReg .x24 = u2.getReg .x24 + u2.getReg .x31 := by
    rw [← hu3]
    simp only [SymState.toState_getReg,hdrResult,RegFile.get,RegFile.set]
    split <;> rfl
  have s10 : plainAt 3 c = true → u3.getReg .x10 = u2.getReg .x26 := by
    intro hp
    rw [← hu3]
    simp only [SymState.toState_getReg,hdrResult,hp,if_true,RegFile.get,RegFile.set]
    rfl
  have s17 : plainAt 3 c = false → u3.getReg .x17 = u2.getReg .x17 + 340#64 := by
    intro hp
    rw [← hu3]
    simp only [SymState.toState_getReg,hdrResult,hp,Bool.false_eq_true,if_false,RegFile.get,
      RegFile.set]
    rfl
  have n3 : NodeRegs u3 .x28 .x29 .x30 (x c) := by
    have inp : NodeAt u2 (BitVec.ofNat 64 (src+24*c)) (x c) := by
      have i0 : NodeAt s (BitVec.ofNat 64 (src+24*c)) (x c) := h.gen.inputs c hc
      unfold NodeAt at i0 ⊢
      rw [m2,m2,m2]
      exact i0
    rw [NodeAt,bv_ofNat_add,bv_ofNat_add] at inp
    rw [← hu3]
    unfold NodeRegs
    simp only [SymState.toState_getReg,hdrResult,RegFile.get,RegFile.set]
    split <;> simp only [E.eval,Addr.toE_eval,addr,Nat.add_zero] <;> exact inp
  refine ⟨u3,(st2.trans st3).of_eq rfl rfl,⟨?_,n3,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [loopPC,if_neg (by omega)]; exact p3
  · rw [r3 _ (by decide),keep2 _ (by decide),
      fx _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gen.x5
  · rw [r3 _ (by decide),keep2 _ (by decide),
      fx _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gen.x11
  · rw [r3 _ (by decide),keep2 _ (by decide),
      fx _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gen.x12
  · rw [h13,keep2 _ (by decide),h.x24]
    rfl
  · rw [k3,top]
  · rw [r3 _ (by decide),keep2 _ (by decide),
      fx _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gen.x25
  · rw [r3 _ (by decide),keep2 _ (by decide),
      fx _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gen.x27
  · split
    next plain =>
      rw [s10 (decide_eq_true plain),keep2 _ (by decide),
        fx _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.gen.x26
    next abs =>
      have hp : plainAt 3 c = false := decide_eq_false abs
      rw [s17 hp,r2 _ (by decide),top]
      exact h.x17 (by omega)
  · intro r hr
    by_cases e : r = .x4
    · subst e
      rw [r3 _ (by decide),a2,MachineState.getReg_setReg_eq (by decide)]
    · rw [r3 r (not_mem_of_sub5 (by decide) hr),r2 r (by simpa using e),
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm e)]
  · rw [h21,x21,show (24#64 : Word) = BitVec.ofNat 64 24 from rfl,bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by ring)
  · rw [h24,keep2 _ (by decide),keep2 _ (by decide),h.x24,h.x31]
    exact hdr3_succ lf c (by omega)
  · intro a
    rw [m3,m2]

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

theorem base5_plain {c : Nat} (h : c < 13) : kgBase5 c = 0x160c#64 := by
  unfold kgBase5; rw [if_pos h]

theorem base5_abs {c : Nat} (h : 13 ≤ c) : kgBase5 c = 0x1678#64 := by
  unfold kgBase5; rw [if_neg (by omega)]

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

def EndOK5 (image : Image) (tab dst c : Nat) : Prop :=
  ∀ {y : MachineState} {x : Node}, y.pc = kgSite5 c + 4#64 → NodeRegs y .x28 .x29 .x30 x →
    y.getReg .x8 = kgBase5 c → y.getReg .x9 = BitVec.ofNat 64 (dst+24*(c-19)) →
    (c < 19 → y.getReg .x14 = BitVec.ofNat 64 (pairA (pairIndex (row91 3) c))) →
    y.getReg .x15 = kgEnd5 dst c → y.getReg .x22 = 0x3600#64 →
    y.getReg .x23 = BitVec.ofNat 64 tab →
    ∃ t, Steps image y (ext5 c) (ext5 c) t ∧ t.pc = kgStart5 (c+1) ∧
      RegsPreserved (.x8 :: .x9 :: .x14 :: .x15 :: walkRegs) y t ∧ Saved dst (row91 3) c y t x ∧
      t.getReg .x8 = kgBase5 (c+1) ∧
      t.getReg .x9 = BitVec.ofNat 64 (dst+24*(c+1-19)) ∧
      (c+1 < 19 → t.getReg .x14 = BitVec.ofNat 64 (pairA (pairIndex (row91 3) (c+1)))) ∧
      t.getReg .x15 = kgEnd5 dst (c+1) ∧
      (c = 12 → t.getReg .x17 + 340#64 = pointerBase tab 3 13 42) ∧
      (c ≠ 12 → t.getReg .x17 = y.getReg .x17)

theorem end_ok5 {src dst : Nat} (code : CodeAt image kgLeaf5 leafCode5) (space : Space src dst)
    (c : Nat) (hc : c < 22) : EndOK5 image tab dst c := by
  intro y x py nd y8 y9 y14 y15 y22 y23
  have p3 : (row91 3).plain = 13 := plain3
  have m3 : (row91 3).m = 7 := rfl
  by_cases c12 : c < 12
  · have i14 := y14 (by omega)
    have pidx : pairIndex (row91 3) c = c/2 := by unfold pairIndex; rw [if_pos (by omega)]
    rw [pidx] at i14
    have b8 : kgBase5 (c+1) = kgBase5 c := by
      rw [base5_plain (c := c+1) (by omega),base5_plain (c := c) (by omega)]
    have e15 : kgEnd5 dst (c+1) = kgEnd5 dst c := by
      rw [end5_plain (c := c+1) (by omega),end5_plain (c := c) (by omega)]
    by_cases ev : c % 2 = 0
    · -- even member of a plain pair
      have site : kgSite5 c + 4#64 = 0x1614#64 := by unfold kgSite5; rw [if_pos c12,if_pos ev]; rfl
      rw [site] at py
      obtain ⟨t,st,pt,rg,pw⟩ := even_run (base := 0x1614#64) (by omega)
        (sub_at5 code 4 4 (by decide)) py i14 nd
      have k : ext5 c = 4 := by unfold ext5; split_ifs; omega
      refine ⟨t,k ▸ st,?_,rg.mono (by decide),?_,?_,?_,?_,?_,?_,?_⟩
      · rw [pt]; unfold kgStart5 kgSite5
        split_ifs <;> first | omega | rfl
      · unfold Saved; rw [if_pos (by omega)]
        have : memberIndex (row91 3) c = 0 := by unfold memberIndex; rw [if_pos (by omega)]; omega
        rw [pidx,this]; exact pw
      · rw [rg _ (by decide),y8,b8]
      · rw [rg _ (by decide),y9]; exact congrArg (BitVec.ofNat 64) (by omega)
      · intro _
        rw [rg _ (by decide),i14]
        unfold pairIndex; rw [if_pos (by omega)]
        congr 2; omega
      · rw [rg _ (by decide),y15,e15]
      · intro e; omega
      · intro _; exact rg _ (by decide)
    · -- odd member of a plain pair, then the pair loop
      have site : kgSite5 c + 4#64 = 0x1628#64 := by unfold kgSite5; rw [if_pos c12,if_neg ev]; rfl
      rw [site] at py
      obtain ⟨t1,st1,pt1,rg1,t14,pw⟩ := odd_run (base := 0x1628#64) (by omega)
        (sub_at5 code 9 7 (by decide)) py i14 nd
      have mi : memberIndex (row91 3) c = 1 := by unfold memberIndex; rw [if_pos (by omega)]; omega
      have c15 : t1.getReg .x15 = 0x37b0#64 := by
        rw [rg1 _ (by decide),y15,end5_plain (by omega)]
      obtain ⟨t2,st2,pt2,rg2,mt2⟩ := pair_loop5 (sub_at5 code 16 1 (by decide)) (pt1.trans rfl)
        (by unfold pairA; omega) (by omega) t14 c15
      by_cases e11 : c = 11
      · -- the last plain pair: on to chain 12
        subst e11
        have pt2' : t2.pc = 0x1648#64 := by rw [pt2]; decide
        obtain ⟨t,st3,pt3,rg3,mt3⟩ := pick5_run (sub_at5 code 17 2 (by decide)) pt2'
        have x14' : t2.getReg .x14 = BitVec.ofNat 64 (pairA (11/2+1)) := by
          rw [rg2 _ (by decide),t14]
        refine ⟨t,(st1.trans st2).trans st3,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · rw [pt3,x14']; decide
        · exact (RegsPreserved.trans (c := .x8 :: .x9 :: .x14 :: .x15 :: walkRegs) rg1 rg2
            (by decide) (by decide)).trans rg3 (by decide) (by decide)
        · unfold Saved; rw [if_pos (by decide),pidx,mi]
          exact (pw.mem_eq mt2).mem_eq mt3
        · rw [rg3 _ (by decide),rg2 _ (by decide),rg1 _ (by decide),y8,b8]
        · rw [rg3 _ (by decide),rg2 _ (by decide),rg1 _ (by decide),y9]
        · intro _
          rw [rg3 _ (by decide),x14']; decide
        · rw [rg3 _ (by decide),rg2 _ (by decide),c15,end5_plain (c := 11+1) (by omega)]
        · intro h; exact absurd h (by decide)
        · intro _; rw [rg3 _ (by decide),rg2 _ (by decide),rg1 _ (by decide)]
      · have k : ext5 c = 7 + 1 := by unfold ext5; split_ifs; omega
        refine ⟨t2,k ▸ st1.trans st2,?_,rg1.trans rg2 (by decide) (by decide),?_,?_,?_,?_,?_,?_,?_⟩
        · rw [pt2,if_neg (by unfold pairA; omega)]
          unfold kgStart5 kgSite5
          split_ifs <;> first | omega | rfl
        · unfold Saved; rw [if_pos (by omega),pidx,mi]
          exact pw.mem_eq mt2
        · rw [rg2 _ (by decide),rg1 _ (by decide),y8,b8]
        · rw [rg2 _ (by decide),rg1 _ (by decide),y9]; exact congrArg (BitVec.ofNat 64) (by omega)
        · intro _
          rw [rg2 _ (by decide),t14]
          unfold pairIndex; rw [if_pos (by omega)]
          congr 2; omega
        · rw [rg2 _ (by decide),rg1 _ (by decide),y15,e15]
        · intro e; omega
        · intro _; rw [rg2 _ (by decide),rg1 _ (by decide)]
  by_cases e12 : c = 12
  · -- chain 12: even member, then the absorbing pairs through the same loop
    subst e12
    have i14 : y.getReg .x14 = BitVec.ofNat 64 (pairA 6) := y14 (by decide)
    have site : kgSite5 12 + 4#64 = 0x1654#64 := by decide
    rw [site] at py
    obtain ⟨t1,st1,pt1,rg1,pw⟩ := even_run (base := 0x1654#64) (by omega)
      (sub_at5 code 20 4 (by decide)) py i14 nd
    have st2 := symRun_sound midBlk5 (sub_at5 code 24 5 (by decide)) t1 (pt1.trans rfl) trivial
    refine ⟨_,st1.trans st2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp only [Result.toState,SymState.toState_pc,midBlk5.res,E.eval]; decide
    · exact rg1.trans (SymState.regsPreserved (clob := [.x8,.x14,.x15,.x17]) rfl t1 _) (by decide)
        (by decide)
    · unfold Saved; rw [if_pos (by decide)]
      exact pw.mem_eq (SymState.memEq_of_nil rfl t1 _)
    · simp only [Result.toState,SymState.toState_getReg,midBlk5.res,RegFile.get,RegFile.set,E.eval,
        BinOp.eval]
      rw [rg1 _ (by decide),y8]; decide
    · simp only [Result.toState,SymState.toState_getReg,midBlk5.res,RegFile.get,RegFile.set,E.eval]
      rw [rg1 _ (by decide),y9]
    · intro _
      simp only [Result.toState,SymState.toState_getReg,midBlk5.res,RegFile.get,RegFile.set,E.eval,
        BinOp.eval]
      rw [rg1 _ (by decide),i14]
      decide
    · simp only [Result.toState,SymState.toState_getReg,midBlk5.res,RegFile.get,RegFile.set,E.eval,
        BinOp.eval]
      rw [rg1 _ (by decide),y22,end5_abs (c := 12+1) (by omega) (by omega)]
      decide
    · intro _
      simp only [Result.toState,SymState.toState_getReg,midBlk5.res,RegFile.get,RegFile.set,E.eval,
        BinOp.eval]
      rw [rg1 _ (by decide),y23,BitVec.add_assoc,
        show (18446744073709551444#64 + 340#64 : Word) = BitVec.ofNat 64 168 from rfl,bv_ofNat_add]
      rfl
    · intro h; exact absurd rfl h
  by_cases c19 : c < 19
  · -- absorbing pairs
    have i14 := y14 c19
    have pidx : pairIndex (row91 3) c = 7 + (c-13)/2 := by
      unfold pairIndex; rw [if_neg (by omega),p3,m3]
    rw [pidx] at i14
    have b8 : kgBase5 (c+1) = kgBase5 c := by
      rw [base5_abs (c := c+1) (by omega),base5_abs (c := c) (by omega)]
    by_cases od : c % 2 = 1
    · -- even member
      have e15 : kgEnd5 dst (c+1) = kgEnd5 dst c := by
        rw [end5_abs (c := c+1) (by omega) (by omega),end5_abs (c := c) (by omega) (by omega)]
      have site : kgSite5 c + 4#64 = 0x1614#64 := by
        unfold kgSite5; rw [if_neg c12,if_neg e12,if_pos c19,if_pos od]; rfl
      rw [site] at py
      obtain ⟨t,st,pt,rg,pw⟩ := even_run (base := 0x1614#64) (by omega)
        (sub_at5 code 4 4 (by decide)) py i14 nd
      have k : ext5 c = 4 := by unfold ext5; split_ifs; omega
      refine ⟨t,k ▸ st,?_,rg.mono (by decide),?_,?_,?_,?_,?_,?_,?_⟩
      · rw [pt]; unfold kgStart5 kgSite5
        split_ifs <;> first | omega | rfl
      · unfold Saved; rw [if_pos (by omega)]
        have : memberIndex (row91 3) c = 0 := by unfold memberIndex; rw [if_neg (by omega),p3]; omega
        rw [pidx,this]; exact pw
      · rw [rg _ (by decide),y8,b8]
      · rw [rg _ (by decide),y9]; exact congrArg (BitVec.ofNat 64) (by omega)
      · intro _
        rw [rg _ (by decide),i14]
        unfold pairIndex; rw [if_neg (by omega),p3,m3]
        congr 2; omega
      · rw [rg _ (by decide),y15,e15]
      · intro e; omega
      · intro _; exact rg _ (by decide)
    · -- odd member, then the pair loop
      have site : kgSite5 c + 4#64 = 0x1628#64 := by
        unfold kgSite5; rw [if_neg c12,if_neg e12,if_pos c19,if_neg od]; rfl
      rw [site] at py
      obtain ⟨t1,st1,pt1,rg1,t14,pw⟩ := odd_run (base := 0x1628#64) (by omega)
        (sub_at5 code 9 7 (by decide)) py i14 nd
      have mi : memberIndex (row91 3) c = 1 := by unfold memberIndex; rw [if_neg (by omega),p3]; omega
      have c15 : t1.getReg .x15 = 0x38d0#64 := by
        rw [rg1 _ (by decide),y15,end5_abs (by omega) c19]
      obtain ⟨t2,st2,pt2,rg2,mt2⟩ := pair_loop5 (sub_at5 code 16 1 (by decide)) (pt1.trans rfl)
        (by unfold pairA; omega) (by omega) t14 c15
      by_cases e18 : c = 18
      · -- the last absorbing pair: on to the roots
        subst e18
        have pt2' : t2.pc = 0x1648#64 := by rw [pt2]; decide
        obtain ⟨t3,st3,pt3,rg3,mt3⟩ := pick5_run (sub_at5 code 17 2 (by decide)) pt2'
        have x14' : t2.getReg .x14 = BitVec.ofNat 64 (pairA (7 + (18-13)/2 + 1)) := by
          rw [rg2 _ (by decide),t14]
        have pt3' : t3.pc = 0x1678#64 := by rw [pt3,x14']; decide
        have st4 := symRun_sound rootEndBlk5 (sub_at5 code 29 1 (by decide)) t3 pt3' trivial
        refine ⟨_,((st1.trans st2).trans st3).trans st4,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · simp only [Result.toState,SymState.toState_pc,rootEndBlk5.res,E.eval]; decide
        · exact ((RegsPreserved.trans (c := .x8 :: .x9 :: .x14 :: .x15 :: walkRegs) rg1 rg2
            (by decide) (by decide)).trans (c := .x8 :: .x9 :: .x14 :: .x15 :: walkRegs) rg3
            (by decide) (by decide)).trans
            (SymState.regsPreserved (clob := [.x15]) rfl t3 _) (by decide) (by decide)
        · unfold Saved; rw [if_pos (by decide),pidx,mi]
          exact ((pw.mem_eq mt2).mem_eq mt3).mem_eq (SymState.memEq_of_nil rfl t3 _)
        · simp only [Result.toState,SymState.toState_getReg,rootEndBlk5.res,RegFile.get,RegFile.set,
            E.eval]
          rw [rg3 _ (by decide),rg2 _ (by decide),rg1 _ (by decide),y8,b8]
        · simp only [Result.toState,SymState.toState_getReg,rootEndBlk5.res,RegFile.get,RegFile.set,
            E.eval]
          rw [rg3 _ (by decide),rg2 _ (by decide),rg1 _ (by decide),y9]
        · intro h; exact absurd h (by decide)
        · simp only [Result.toState,SymState.toState_getReg,rootEndBlk5.res,RegFile.get,RegFile.set,
            E.eval,BinOp.eval]
          rw [rg3 _ (by decide),rg2 _ (by decide),rg1 _ (by decide),y9,
            end5_root (c := 18+1) (by omega),show (72#64 : Word) = BitVec.ofNat 64 72 from rfl,
            bv_ofNat_add]
        · intro h; exact absurd h (by decide)
        · intro _
          simp only [Result.toState,SymState.toState_getReg,rootEndBlk5.res,RegFile.get,RegFile.set,
            E.eval]
          rw [rg3 _ (by decide),rg2 _ (by decide),rg1 _ (by decide)]
      · have e15 : kgEnd5 dst (c+1) = kgEnd5 dst c := by
          rw [end5_abs (c := c+1) (by omega) (by omega),end5_abs (c := c) (by omega) (by omega)]
        have k : ext5 c = 7 + 1 := by unfold ext5; split_ifs; omega
        refine ⟨t2,k ▸ st1.trans st2,?_,rg1.trans rg2 (by decide) (by decide),?_,?_,?_,?_,?_,?_,?_⟩
        · rw [pt2,if_neg (by unfold pairA; omega)]
          unfold kgStart5 kgSite5
          split_ifs <;> first | omega | rfl
        · unfold Saved; rw [if_pos (by omega),pidx,mi]
          exact pw.mem_eq mt2
        · rw [rg2 _ (by decide),rg1 _ (by decide),y8,b8]
        · rw [rg2 _ (by decide),rg1 _ (by decide),y9]; exact congrArg (BitVec.ofNat 64) (by omega)
        · intro _
          rw [rg2 _ (by decide),t14]
          unfold pairIndex; rw [if_neg (by omega),p3,m3]
          congr 2; omega
        · rw [rg2 _ (by decide),rg1 _ (by decide),y15,e15]
        · intro e; omega
        · intro _; rw [rg2 _ (by decide),rg1 _ (by decide)]
  · -- roots
    have site : kgSite5 c + 4#64 = 0x1680#64 := by
      unfold kgSite5; rw [if_neg c12,if_neg e12,if_neg c19]; rfl
    rw [site] at py
    obtain ⟨t1,st1,pt1,rg1,t9,rw1⟩ := root_run (base := 0x1680#64) (i := c-19) space (by omega)
      (sub_at5 code 31 4 (by decide)) py y9 nd
    have c15 : t1.getReg .x15 = BitVec.ofNat 64 (dst+72) := by
      rw [rg1 _ (by decide),y15,end5_root (by omega)]
    have := space.dstHi
    obtain ⟨t,st2,pt,rg2,mt⟩ := root_loop5 (sub_at5 code 35 1 (by decide)) (pt1.trans rfl)
      (by omega) (by omega) t9 c15
    have k : ext5 c = 4 + 1 := by unfold ext5; split_ifs; omega
    refine ⟨t,k ▸ st1.trans st2,?_,rg1.trans rg2 (by decide) (by decide),?_,?_,?_,?_,?_,?_,?_⟩
    · rw [pt]
      by_cases e : c = 21
      · subst e; rw [if_pos (by omega)]; rfl
      · rw [if_neg (by omega)]
        unfold kgStart5 kgSite5
        split_ifs <;> first | omega | rfl
    · unfold Saved; rw [if_neg (by omega),p3]
      exact rw1.mem_eq mt
    · rw [rg2 _ (by decide),rg1 _ (by decide),y8,base5_abs (c := c) (by omega),
        base5_abs (c := c+1) (by omega)]
    · rw [rg2 _ (by decide),t9]; exact congrArg (BitVec.ofNat 64) (by omega)
    · intro h; omega
    · rw [rg2 _ (by decide),c15,end5_root (c := c+1) (by omega)]
    · intro e; omega
    · intro _; rw [rg2 _ (by decide),rg1 _ (by decide)]

/-! ### Chains, the loop and the whole body -/

def charge5 (c : Nat) : ExecCost :=
  let n := (row91 3).top c
  let p := plainAt 3 c
  ⟨10 + stepsPer p*n + ext5 c,10 + cyclesPer p*n + ext5 c,n,n⟩

def total5 : Nat → ExecCost
  | 0 => ⟨0,0,0,0⟩
  | c+1 => (total5 c).add (charge5 c)

theorem piece_run5 {lf src dst c tree : Nat} {s : MachineState} {x : S54F.Sends}
    {v : S54F.Table} (valid : Site tab 3) (space : Space src dst) (hlo : lf < 1024)
    (hc : c < (row91 3).size) (bodies : KgHdrs5 image)
    (call : CodeAt image (kgSite5 c) [callW5]) (fin : EndOK5 image tab dst c)
    (pc : s.pc = kgSite5 c) (h : At5 tab tree lf src dst x c v s) :
    SimRun image s ((row91 3).walkM (address tree lf) v c ((row91 3).top c)
      ((row91 3).start (row91 3).top c) (x c)) (charge5 c).steps fun t w k =>
      t.pc = kgStart5 (c+1) ∧ At5 tab tree lf src dst x (c+1) (Function.update v c w) t ∧
      RegsPreserved (.x4 :: .x8 :: .x9 :: .x14 :: .x15 :: .x21 :: .x24 :: walkRegs) s t ∧
      MemEqOutside (genRange dst) s t ∧ k = charge5 c := by
  have cl : c < 22 := hc
  obtain ⟨head,rest⟩ := split_code (bodies.body (plainAt 3 c))
  obtain ⟨body,back⟩ := split_code rest
  obtain ⟨u,run,wu,ru,x21u,x24u,mu⟩ := begin_run5 space hc h pc call head
  let a := s.setReg .x4 (kgSite5 c+4#64)
  have ga : GenAtBase tab 3 tree lf src dst x c v (fix5 src lf dst a) :=
    h.gen.congr3 (fun r hr => fix5_setReg _ r hr) (fun _ => rfl)
  have fr : WalkFrame 3 c (fix5 src lf dst a) (fix5 src lf dst u) :=
    ⟨fix5_regs (ru.mono (by decide)),fun j _ => mu j⟩
  have bu : BuffersBase tab 3 tree c v u := bufs_mem (ga.bufs.keep valid fr) (fun _ => rfl)
  have walk := run_chain_x17 3 c valid body (tree := tree) hlo hc ((row91 3).top c) 0
    (Nat.zero_add _) bu wu
  rw [S54F.Row.start,Nat.sub_self]
  have steps : (charge5 c).steps = 9+stepsPer (plainAt 3 c)*(row91 3).top c+(1+ext5 c) := by
    simp only [charge5]; omega
  rw [steps]
  refine (SimRun.steps_then run walk).then_steps_var (M := 1+ext5 c) ?_
  rintro y w _ ⟨_,⟨py,node,fy,rfl,y17⟩,_,rfl⟩ _
  let pc' := kgSite5 c + 4#64
  have rb : Steps image y 1 1 (y.setPC pc') := by
    have retpc : y.getReg .x4 &&& ~~~1#64 = pc' := by
      rw [fy.1 .x4 (by decide),ru .x4 (by decide)]
      change (s.setReg .x4 (kgSite5 c+4#64)).getReg .x4 &&& ~~~1#64 = kgSite5 c + 4#64
      rw [MachineState.getReg_setReg_eq (by decide)]
      exact (kg_checked5 c cl).2.1
    have py' : y.pc = next (next (kgTarget5 (plainAt 3 c)) (hdrHead (plainAt 3 c)))
        (loopCode (plainAt 3 c)) := by
      rw [py]; cases plainAt 3 c <;> rfl
    exact retpc ▸ return_step5 back py'
  have nd : NodeRegs (y.setPC pc') .x28 .x29 .x30 (w ((row91 3).top c)) := by
    simpa [NodeRegs] using node
  have ray : RegsPreserved (.x21 :: .x24 :: walkRegs) a (y.setPC pc') := by
    intro r hr
    rw [MachineState.getReg_setPC,
      fy.1 r (fun m => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))]
    exact ru r hr
  have back' (r : Reg) (hr : r ∉ .x21 :: .x24 :: walkRegs) (h4 : r ≠ .x4) :
      (y.setPC pc').getReg r = s.getReg r := by
    rw [ray r hr]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h4)
  have y9 : (y.setPC pc').getReg .x9 = BitVec.ofNat 64 (dst+24*(c-19)) := by
    rw [back' _ (by decide) (by decide)]; exact h.x9
  have y14 : c < 19 → (y.setPC pc').getReg .x14 =
      BitVec.ofNat 64 (pairA (pairIndex (row91 3) c)) := fun hc' => by
    rw [back' _ (by decide) (by decide)]; exact h.x14 hc'
  have y15 : (y.setPC pc').getReg .x15 = kgEnd5 dst c := by
    rw [back' _ (by decide) (by decide)]; exact h.x15
  have y23 : (y.setPC pc').getReg .x23 = BitVec.ofNat 64 tab := by
    rw [back' _ (by decide) (by decide)]
    exact (fix5_reg (src := src) (lf := lf) (dst := dst) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).symm.trans h.gen.x23
  have y8 : (y.setPC pc').getReg .x8 = kgBase5 c := by
    rw [back' _ (by decide) (by decide)]; exact h.x8
  have y22 : (y.setPC pc').getReg .x22 = 0x3600#64 := by
    rw [back' _ (by decide) (by decide)]
    exact (fix5_reg (src := src) (lf := lf) (dst := dst) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).symm.trans h.gen.x22
  obtain ⟨t,st,pt,rg,out,t8,t9,t14,t15,t17a,t17b⟩ :=
    fin (y := y.setPC pc') (x := w ((row91 3).top c)) rfl nd y8 y9 y14 y15 y22 y23
  have fr2 : WalkFrame 3 c (fix5 src lf dst a) (fix5 src lf dst (y.setPC pc')) :=
    ⟨fix5_regs (ray.mono (by decide)),fun j hj => (fy.2 j hj).trans (mu j)⟩
  have gen' : GenAtBase tab 3 tree lf src dst x (c+1) (Function.update v c w)
      (fix5 src lf dst t) :=
    ga.advance valid space hc fr2 (fix5_regs (rg.mono (by decide)))
      (saved_mem out (fun _ => rfl) (fun _ => rfl))
  have tr (r : Reg) (hr : r ∉ .x8 :: .x9 :: .x14 :: .x15 :: walkRegs) : t.getReg r = y.getReg r := by
    rw [rg r hr,MachineState.getReg_setPC]
  refine ⟨_,_,_,le_rfl,rb.trans st,pt,⟨gen',t8,t9,t14,t15,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [tr _ (by decide),fy.1 _ (by decide)]; exact x21u
  · rw [tr _ (by decide),fy.1 _ (by decide)]; exact x24u
  · rw [tr _ (by decide),← MachineState.getReg_setPC (v := pc'),back' _ (by decide) (by decide)]
    exact h.x31
  · intro hp
    by_cases e : c = 12
    · subst e; exact t17a rfl
    · rw [t17b e,MachineState.getReg_setPC,y17 (by rw [plain3] at hp ⊢; omega)]
      exact ptr_step (by rw [plain3] at hp ⊢; omega)
  · intro r hr
    have h4 : r ≠ .x4 := fun e => hr (e ▸ List.mem_cons_self ..)
    rw [rg r (not_mem_of_sub5 (by decide) hr),back' r (not_mem_of_sub5 (by decide) hr) h4]
  · have m1 : MemEqOutside chRng s (y.setPC pc') := fr2.mem
    exact (m1.mono (fun _ ha r hr => ha r (List.mem_cons_of_mem _ hr))).trans
      (Saved.frame space out hc).1
  · simp only [charge5,ExecCost.add,ExecCost.mk.injEq]; omega

theorem start_site5 {c : Nat} (hc : c < 22) : kgStart5 c = kgSite5 c := by
  unfold kgStart5; rw [if_pos hc]

theorem prefix_run5 {lf src dst tree : Nat} {s : MachineState} {x : S54F.Sends}
    (valid : Site tab 3) (space : Space src dst) (hlo : lf < 1024)
    (bodies : KgHdrs5 image) (code : CodeAt image kgLeaf5 leafCode5)
    (pc : s.pc = kgStart5 0) (h : At5 tab tree lf src dst x 0 (fun _ _ => 0) s)
    (c : Nat) (hc : c ≤ (row91 3).size) :
    SimRun image s ((row91 3).runM (address tree lf) (row91 3).top x c) (total5 c).steps
      fun t v k => t.pc = kgStart5 c ∧ At5 tab tree lf src dst x c v t ∧
        RegsPreserved (.x4 :: .x8 :: .x9 :: .x14 :: .x15 :: .x21 :: .x24 :: walkRegs) s t ∧
        MemEqOutside (genRange dst) s t ∧ k = total5 c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM,show total5 0 = ⟨0,0,0,0⟩ from rfl]
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,h,RegsPreserved.refl _ _,MemEqOutside.refl _ _,rfl⟩
  | succ c ih =>
    have cl : c < 22 := by have := size3; omega
    rw [S54F.Row.runM,show total5 (c+1) = (total5 c).add (charge5 c) from rfl]
    refine ((ih (by omega)).bind (fun t v _ ht _ =>
      simMapBind (piece_run5 valid space hlo (by rw [size3]; exact cl) bodies (call_at5 code c cl)
        (end_ok5 code space c cl) (ht.1.trans (start_site5 cl)) ht.2.1)
        (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,_,r1,m1,rfl⟩,_,⟨w,⟨p,h',r2,m2,rfl⟩,rfl⟩,_,rfl⟩ _
    exact ⟨p,h',r1.trans r2 (fun _ z => z) (fun _ z => z),m1.trans m2,rfl⟩

/-- The chain invariant at the first chain, after `addi x14,x22,0 ; addi x15,x22,432 ; auipc x8,0`. -/
theorem setup_run5 {tree lf src dst : Nat} {x : S54F.Sends} {s : MachineState} (hlo : lf < 1024)
    (code : CodeAt image kgLeaf5 leafCode5) (pc : s.pc = kgLeaf5)
    (g : GenAtBase tab 3 tree lf src dst x 0 (fun _ _ => 0) s)
    (x31 : s.getReg .x31 = 0x10000000#64) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = kgStart5 0 ∧ RegsPreserved [.x8,.x14,.x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ At5 tab tree lf src dst x 0 (fun _ _ => 0) t := by
  have st := symRun_sound setupBlk5 (sub_at5 code 0 3 (by decide)) s pc trivial
  have rg : RegsPreserved [.x8,.x14,.x15] s (setupBlk5.res.toState s) :=
    SymState.regsPreserved rfl s _
  have mt : ∀ a, (setupBlk5.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  refine ⟨_,st,?_,rg,mt,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp only [Result.toState,SymState.toState_pc,setupBlk5.res,E.eval]; decide
  · refine g.congr4 (fun r hr => ?_) mt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
    · exact g.x9.symm
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
    · exact g.x21.symm
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
    · exact g.x24.symm
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
    · rw [fix5_reg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        rg _ (by decide)]
  · simp only [Result.toState,SymState.toState_getReg,setupBlk5.res,RegFile.get,RegFile.set,E.eval]
    decide
  · rw [rg _ (by decide),g.x9]; rfl
  · intro _
    simp only [Result.toState,SymState.toState_getReg,setupBlk5.res,RegFile.get,RegFile.set,E.eval,
      BinOp.eval]
    rw [g.x22]; decide
  · simp only [Result.toState,SymState.toState_getReg,setupBlk5.res,RegFile.get,RegFile.set,E.eval,
      BinOp.eval]
    rw [g.x22,end5_plain (by omega)]
    decide
  · rw [rg _ (by decide),g.x21]; rfl
  · rw [rg _ (by decide),g.x24,hdr3_zero lf hlo]
  · rw [rg _ (by decide)]; exact x31
  · intro hp; exact absurd hp (by decide)

/-- Entire keygen generation body. Only the two scratch regions and the 72-byte output may
change. `x4` holds the last return address, `x21` the next leaf's starts and `x9` the next leaf's
output; `x8`, `x14`, `x15` and `x24` are spent. -/
theorem leaf_run5 {lf src dst tree : Nat} {s : MachineState} (valid : Site tab 3)
    {co : List Nat} (space : Space src dst) (hlo : lf < 1024) (bodies : KgHdrs5 image)
    (link : CodeAt image kgLeaf5 leafCode5) (pc : s.pc = kgLeaf5)
    (h : GenAtBase tab 3 tree lf src dst (startOf 3 co lf) 0 (fun _ _ => 0) s)
    (x31 : s.getReg .x31 = 0x10000000#64) :
    SimRun image s (htLeafM ((3 : Fin 4) : Nat) tree lf co false)
      (3 + (total5 (row91 3).size).steps) fun t y k =>
      t.pc = 0x1694#64 ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase tab 3 tree 0 (fun _ _ => 0) t ∧
      RegsPreserved (.x4 :: .x8 :: .x9 :: .x14 :: .x15 :: .x21 :: .x24 :: walkRegs) s t ∧
      t.getReg .x21 = BitVec.ofNat 64 (src+528) ∧ t.getReg .x9 = BitVec.ofNat 64 (dst+72) ∧
      t.getReg .x31 = 0x10000000#64 ∧ MemEqOutside (genRange dst) s t ∧
      k = (⟨3,3,0,0⟩ : ExecCost).add (total5 (row91 3).size) := by
  obtain ⟨s1,st,p1,r1,m1,h1⟩ := setup_run5 hlo link pc h x31
  rw [generate_eq]
  refine SimRun.steps_then st (simMapBind (prefix_run5 valid space hlo bodies link p1 h1 _ le_rfl) _)
    |>.conseq le_rfl ?_
  rintro t y k ⟨k',⟨v,⟨p,g,r,m,e⟩,rfl⟩,_,rfl⟩ _
  refine ⟨p.trans rfl,rfl,rfl,?_,bufs_mem g.gen.restart (fun _ => rfl),?_,?_,?_,g.x31,?_,?_⟩
  · intro i hi
    have endAt := g.gen.outs i (by unfold S54F.Row.size; omega)
    interval_cases i <;> exact endAt
  · exact (r1.mono (by decide)).trans r (fun _ z => z) (fun _ z => z)
  · rw [g.x21,size3]
  · rw [g.x9,size3]
  · intro a ha; exact (m a ha).trans (m1 a)
  · rw [e]

set_option maxHeartbeats 600000 in
/-- The keygen image only carries the odd table. -/
theorem leaf_run_keygen5 {image : Image} {s : MachineState}
    {tree lf src dst : Nat} {co : List Nat} (space : Space src dst) (hlo : lf < 1024)
    (bodies : KgHdrs5 image) (link : CodeAt image kgLeaf5 leafCode5) (pc : s.pc = kgLeaf5)
    (h : GenAtBase 0xfff9f0 3 tree lf src dst (startOf 3 co lf) 0 (fun _ _ => 0) s)
    (x31 : s.getReg .x31 = 0x10000000#64) :
    SimRun image s (htLeafM 3 tree lf co false) (3 + (total5 (row91 3).size).steps) fun t y k =>
      t.pc = 0x1694#64 ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase 0xfff9f0 3 tree 0 (fun _ _ => 0) t ∧
      RegsPreserved (.x4 :: .x8 :: .x9 :: .x14 :: .x15 :: .x21 :: .x24 :: walkRegs) s t ∧
      t.getReg .x21 = BitVec.ofNat 64 (src+528) ∧ t.getReg .x9 = BitVec.ofNat 64 (dst+72) ∧
      t.getReg .x31 = 0x10000000#64 ∧ MemEqOutside (genRange dst) s t ∧
      k = (⟨3,3,0,0⟩ : ExecCost).add (total5 (row91 3).size) :=
  leaf_run5 (tab := 0xfff9f0) (co := co) (by unfold Site; decide) space hlo bodies link pc h x31

theorem leaf_charge5 : (⟨3,3,0,0⟩ : ExecCost).add (total5 (row91 3).size) = ⟨18504,140472,924,924⟩ := by
  decide +kernel

theorem leaf_steps5 : 3 + (total5 (row91 3).size).steps = 18504 := by decide +kernel

end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine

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

/-- Registers outside `clob` agree after `fix4` on both sides. -/
theorem fix4_regs {src lf dst : Nat} {s t : MachineState} {clob : List Reg}
    (h : RegsPreserved (.x9 :: .x14 :: .x15 :: .x21 :: .x24 :: clob) s t) :
    RegsPreserved clob (fix4 src lf dst s) (fix4 src lf dst t) := by
  intro r hr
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
  rw [fix4_reg e9 e14 e15 e21 e24,fix4_reg e9 e14 e15 e21 e24]
  exact h r (by simp [e9,e14,e15,e21,e24,hr])

theorem fix4_setReg {src lf dst : Nat} {s : MachineState} {q : Reg} (a : Word) (r : Reg)
    (hr : r ≠ q) : (fix4 src lf dst (s.setReg q a)).getReg r = (fix4 src lf dst s).getReg r := by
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
  rw [fix4_reg e9 e14 e15 e21 e24,fix4_reg e9 e14 e15 e21 e24,
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]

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
def kgStart4 (c : Nat) : Word := if c < 22 then kgSite4 c else 0x16c4#64
def kgDelta4 (c : Nat) := (kgTarget4 (plainAt 3 c) - kgSite4 c).toNat % 2^21
def kgCall4 (c : Nat) := jalX4 (kgDelta4 c)

def leafCode4 : List (BitVec 32) :=
  setup4 ++ ([kgCall4 0] ++ evenCode ++ [kgCall4 1] ++ oddCode ++ [decW,bnePair]) ++
  ([kgCall4 12] ++ evenCode ++ midCode) ++
  ([kgCall4 13] ++ evenCode ++ [kgCall4 14] ++ oddCode ++ [decW,bnePair]) ++ [set3W] ++
  ([kgCall4 19] ++ rootCode4 ++ [decW,bneRoot])

theorem leaf_length4 : leafCode4.length = 48 := by decide +kernel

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

theorem kg_checked4 (c : Nat) (hc : c < 22) : KgCallOK4 c := by
  have all : ∀ b : Fin 22, KgCallOK4 b.val := by decide +kernel
  exact all ⟨c,hc⟩

theorem sub_at4 (h : CodeAt image kgLeaf4 leafCode4) (i n : Nat) {pc : Word}
    {code : List (BitVec 32)}
    (e : (leafCode4.drop i).take n = code ∧ kgLeaf4 + BitVec.ofNat 64 (4*i) = pc ∧
      i + n ≤ leafCode4.length) :
    CodeAt image pc code := by
  obtain ⟨e1,e2,e3⟩ := e
  have := CodeAt.sub h i n e3
  rwa [e1,e2] at this

theorem call_at4 (h : CodeAt image kgLeaf4 leafCode4) (c : Nat) (hc : c < 22) :
    CodeAt image (kgSite4 c) [kgCall4 c] := by
  obtain ⟨_,_,_,e1,e2,e3⟩ := kg_checked4 c hc
  exact sub_at4 h (idx4 c) 1 ⟨e1,e2,e3⟩

structure KgHdrs4 (im : Image) : Prop where
  body : ∀ p : Bool, CodeAt im (kgTarget4 p) (kgHdr p)

/-! ### Small steps -/

private theorem call_step4 {a : MachineState} {imm : BitVec 21}
    (hf : fetch image a = some (.base (.JAL .x4 imm))) :
    Steps image a 1 1 ((a.setReg .x4 (a.pc + 4#64)).setPC (a.pc + signExtend21 imm)) := by
  have hs : ordinaryStep a (.base (.JAL .x4 imm)) =
      some ((a.setReg .x4 (a.pc + 4#64)).setPC (a.pc + signExtend21 imm)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem return_step4 {s : MachineState} (link : CodeAt image base kgRet)
    (h : s.pc = base) : Steps image s 1 1 (s.setPC (s.getReg .x4 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x4 0#12)) :=
    (CodeAt.fetch_at link 0 0x00020067#32 rfl s (by simpa using h)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x4 0#12)) =
      some (s.setPC (s.getReg .x4 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

private theorem call_regs4 (s : MachineState) (a p : Word) :
    RegsPreserved [.x4] s ((s.setReg .x4 a).setPC p) := by
  intro r h
  rw [MachineState.getReg_setPC]
  exact x4_regs s a r h

private theorem not_mem_of_sub4 {r : Reg} {l m : List Reg} (hl : ∀ q ∈ l, q ∈ m)
    (hr : r ∉ m) : r ∉ l := fun hm => hr (hl r hm)

/-! ### The call and the header -/

theorem begin_run4 {tree lf src dst c : Nat} {s : MachineState}
    {x : S54F.Sends} {v : S54F.Table} (space : Space src dst)
    (hc : c < (row91 3).size) (h : At4 tab tree lf src dst x c v s) (pc : s.pc = kgSite4 c)
    (call : CodeAt image (kgSite4 c) [kgCall4 c])
    (head : CodeAt image (kgTarget4 (plainAt 3 c)) (hdrHead (plainAt 3 c))) :
    ∃ t, Steps image s 9 9 t ∧
      WalkAtBase tab (next (kgTarget4 (plainAt 3 c)) (hdrHead (plainAt 3 c))) 3 lf c 0
        ((row91 3).top c) (x c) t ∧
      RegsPreserved (.x21 :: .x24 :: walkRegs) (s.setReg .x4 (kgSite4 c + 4#64)) t ∧
      t.getReg .x21 = BitVec.ofNat 64 (src+24*(c+1)) ∧
      t.getReg .x24 = packHdr0 0 KIND_F_HT 3 lf (c+1) 0 0 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have cl : c < 22 := hc
  have top : (row91 3).top c = 42 := by
    change 43 - (if c < 0 then 1 else 0) - 1 = 42
    rw [if_neg (by omega)]
  -- the call
  obtain ⟨isc,tgt,_⟩ := kg_checked4 c cl
  have hf : fetch image s = some (.base (.JAL .x4 (BitVec.ofNat 21 (kgDelta4 c)))) :=
    (CodeAt.fetch_at call 0 (kgCall4 c) rfl s (by rw [pc]; simp)).trans (isCallX4_eq _ _ isc)
  have st2 := call_step4 hf
  rw [pc,tgt] at st2
  generalize hu2 : (s.setReg .x4 (kgSite4 c + 4#64)).setPC (kgTarget4 (plainAt 3 c)) = u2 at st2
  have p2 : u2.pc = kgTarget4 (plainAt 3 c) := by rw [← hu2]; rfl
  have r2 : RegsPreserved [.x4] s u2 := by rw [← hu2]; exact call_regs4 s _ _
  have a2 : u2.getReg .x4 = kgSite4 c + 4#64 := by
    rw [← hu2,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)]
  have m2 : ∀ a, u2.getMem a = s.getMem a := by rw [← hu2]; exact fun _ => rfl
  have keep2 (r : Reg) (a : r ≠ .x4) : u2.getReg r = s.getReg r := r2 r (by simpa using a)
  have fx (r : Reg) (a9 : r ≠ .x9) (a14 : r ≠ .x14) (a15 : r ≠ .x15) (a21 : r ≠ .x21)
      (a24 : r ≠ .x24) : s.getReg r = (fix4 src lf dst s).getReg r :=
    (fix4_reg a9 a14 a15 a21 a24).symm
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
    ((hdrResult (plainAt 3 c)).pc.eval u2 + (kgTarget4 (plainAt 3 c)-0x1000#64)) = u3 at st3
  have p3 : u3.pc = next (kgTarget4 (plainAt 3 c)) (hdrHead (plainAt 3 c)) := by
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
      fx _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gen.x5
  · rw [r3 _ (by decide),keep2 _ (by decide),
      fx _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gen.x11
  · rw [r3 _ (by decide),keep2 _ (by decide),
      fx _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gen.x12
  · rw [h13,keep2 _ (by decide),h.x24]
    rfl
  · rw [k3,top]
  · rw [r3 _ (by decide),keep2 _ (by decide),
      fx _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gen.x25
  · rw [r3 _ (by decide),keep2 _ (by decide),
      fx _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.gen.x27
  · split
    next plain =>
      rw [s10 (decide_eq_true plain),keep2 _ (by decide),
        fx _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.gen.x26
    next abs =>
      have hp : plainAt 3 c = false := decide_eq_false abs
      rw [s17 hp,r2 _ (by decide),top]
      exact h.x17 (by omega)
  · intro r hr
    by_cases e : r = .x4
    · subst e
      rw [r3 _ (by decide),a2,MachineState.getReg_setReg_eq (by decide)]
    · rw [r3 r (not_mem_of_sub4 (by decide) hr),r2 r (by simpa using e),
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm e)]
  · rw [h21,x21,show (24#64 : Word) = BitVec.ofNat 64 24 from rfl,bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by ring)
  · rw [h24,keep2 _ (by decide),keep2 _ (by decide),h.x24,h.x31]
    exact hdr3_succ lf c (by omega)
  · intro a
    rw [m3,m2]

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

theorem dec_eq {n : Nat} (hn : n < 7) :
    BitVec.ofNat 64 (n+1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  interval_cases n <;> rfl

theorem ofNat_ne_zero {n : Nat} (hn : n < 7) (h : n ≠ 0) : BitVec.ofNat 64 n ≠ 0#64 := by
  interval_cases n <;> first | exact absurd rfl h | decide

/-- Loop control `addi x15,x15,-1 ; bne x15,x0,back`. -/
theorem loop_ctl {code : List (BitVec 32)} {pc back fall : Word} {r : Result}
    (blk : symRun {} code pc 2 = some r)
    (shape : r = ⟨⟨(RegFile.init).set .x15 (E.bin .add (.reg .x15) (.c 18446744073709551615#64)),[],[]⟩,
      .ite .ne (E.bin .add (.reg .x15) (.c 18446744073709551615#64)) (.c 0#64) (.c back) (.c fall),
      .branch,2,2⟩)
    (hcode : CodeAt image pc code) {y : MachineState} (hp : y.pc = pc) {n : Nat}
    (x15 : y.getReg .x15 = BitVec.ofNat 64 (n+1)) (hn : n < 7) :
    ∃ t, Steps image y 2 2 t ∧ t.pc = (if n = 0 then fall else back) ∧ RegsPreserved [.x15] y t ∧
      t.getReg .x15 = BitVec.ofNat 64 n ∧ ∀ a, t.getMem a = y.getMem a := by
  subst shape
  refine ⟨_,symRun_sound blk hcode y hp trivial,?_,SymState.regsPreserved rfl y _,?_,
    SymState.memEq_of_nil rfl y _⟩
  · simp only [Result.toState,SymState.toState_pc,E.eval,BinOp.eval,CmpOp.eval,x15,dec_eq hn]
    by_cases e : n = 0
    · subst e; rfl
    · rw [if_neg e,if_pos (bne_iff_ne.mpr (ofNat_ne_zero hn e))]
  · simp only [Result.toState,SymState.toState_getReg,RegFile.get,RegFile.set,E.eval,BinOp.eval,
      x15,dec_eq hn]

/-! ### What each end block does -/

/-- Steps of chain `c`'s end block, from the return point to the next call. -/
def ext4 (c : Nat) : Nat :=
  if c < 12 then (if c % 2 = 0 then 4 else 9) else if c = 12 then 7
  else if c < 19 then (if c % 2 = 1 then 4 else if c = 18 then 10 else 9) else 6

def EndOK4 (image : Image) (tab dst c : Nat) : Prop :=
  ∀ {y : MachineState} {x : Node}, y.pc = kgSite4 c + 4#64 → NodeRegs y .x28 .x29 .x30 x →
    y.getReg .x9 = BitVec.ofNat 64 (dst+24*(c-19)) →
    (c < 19 → y.getReg .x14 = BitVec.ofNat 64 (pairA (pairIndex (row91 3) c))) →
    y.getReg .x15 = BitVec.ofNat 64 (cnt4 c) → y.getReg .x23 = BitVec.ofNat 64 tab →
    ∃ t, Steps image y (ext4 c) (ext4 c) t ∧ t.pc = kgStart4 (c+1) ∧
      RegsPreserved (.x9 :: .x14 :: .x15 :: walkRegs) y t ∧ Saved dst (row91 3) c y t x ∧
      t.getReg .x9 = BitVec.ofNat 64 (dst+24*(c+1-19)) ∧
      (c+1 < 19 → t.getReg .x14 = BitVec.ofNat 64 (pairA (pairIndex (row91 3) (c+1)))) ∧
      t.getReg .x15 = BitVec.ofNat 64 (cnt4 (c+1)) ∧
      (c = 12 → t.getReg .x17 + 340#64 = pointerBase tab 3 13 42) ∧
      (c ≠ 12 → t.getReg .x17 = y.getReg .x17)

theorem size_lt {c : Nat} (hc : c < 22) : c < (row91 3).plain + 6 ∨ (row91 3).plain + 6 ≤ c := by
  omega

theorem end_ok4 {src dst : Nat} (code : CodeAt image kgLeaf4 leafCode4) (space : Space src dst)
    (c : Nat) (hc : c < 22) : EndOK4 image tab dst c := by
  intro y x py nd y9 y14 y15 y23
  have p3 : (row91 3).plain = 13 := plain3
  have m3 : (row91 3).m = 7 := rfl
  by_cases c12 : c < 12
  · have i14 := y14 (by omega)
    have pidx : pairIndex (row91 3) c = c/2 := by unfold pairIndex; rw [if_pos (by omega)]
    rw [pidx] at i14
    by_cases ev : c % 2 = 0
    · -- even member of a plain pair
      have site : kgSite4 c + 4#64 = 0x1610#64 := by unfold kgSite4; rw [if_pos c12,if_pos ev]; rfl
      rw [site] at py
      obtain ⟨t,st,pt,rg,pw⟩ := even_run (base := 0x1610#64) (by omega)
        (sub_at4 code 3 4 (by decide)) py i14 nd
      have k : ext4 c = 4 := by unfold ext4; split_ifs <;> omega
      refine ⟨t,k ▸ st,?_,rg.mono (by decide),?_,?_,?_,?_,?_,?_⟩
      · rw [pt]; unfold kgStart4 kgSite4
        split_ifs <;> first | omega | rfl
      · unfold Saved; rw [if_pos (by omega)]
        have : memberIndex (row91 3) c = 0 := by unfold memberIndex; rw [if_pos (by omega)]; omega
        rw [pidx,this]; exact pw
      · rw [rg _ (by decide),y9]; exact congrArg (BitVec.ofNat 64) (by omega)
      · intro _
        rw [rg _ (by decide),i14]
        unfold pairIndex; rw [if_pos (by omega)]
        congr 2; omega
      · rw [rg _ (by decide),y15]
        congr 1; unfold cnt4; split_ifs <;> omega
      · intro e; omega
      · intro _; exact rg _ (by decide)
    · -- odd member of a plain pair, then the loop control
      have site : kgSite4 c + 4#64 = 0x1624#64 := by unfold kgSite4; rw [if_pos c12,if_neg ev]; rfl
      rw [site] at py
      obtain ⟨t1,st1,pt1,rg1,t14,pw⟩ := odd_run (base := 0x1624#64) (by omega)
        (sub_at4 code 8 7 (by decide)) py i14 nd
      have c15 : t1.getReg .x15 = BitVec.ofNat 64 ((5-c/2)+1) := by
        rw [rg1 _ (by decide),y15]
        congr 1; unfold cnt4; split_ifs <;> omega
      obtain ⟨t,st2,pt,rg2,t15,mt⟩ := loop_ctl loopP1 rfl (sub_at4 code 15 2 (by decide))
        (pt1.trans rfl) c15 (by omega)
      have k : ext4 c = 7 + 2 := by unfold ext4; split_ifs <;> omega
      refine ⟨t,k ▸ st1.trans st2,?_,rg1.trans rg2 (by decide) (by decide),?_,?_,?_,?_,?_,?_⟩
      · rw [pt]
        by_cases e : c = 11
        · subst e; rfl
        · rw [if_neg (by omega)]
          unfold kgStart4 kgSite4
          split_ifs <;> first | omega | rfl
      · unfold Saved; rw [if_pos (by omega)]
        have : memberIndex (row91 3) c = 1 := by unfold memberIndex; rw [if_pos (by omega)]; omega
        rw [pidx,this]
        exact pw.mem_eq mt
      · rw [rg2 _ (by decide),rg1 _ (by decide),y9]; exact congrArg (BitVec.ofNat 64) (by omega)
      · intro _
        rw [rg2 _ (by decide),t14]
        unfold pairIndex; rw [if_pos (by omega)]
        congr 2; omega
      · rw [t15]
        congr 1; unfold cnt4; split_ifs <;> omega
      · intro e; omega
      · intro _; rw [rg2 _ (by decide),rg1 _ (by decide)]
  by_cases e12 : c = 12
  · -- chain 12: even member, then the next pair, the table pointer and the count
    subst e12
    have i14 : y.getReg .x14 = BitVec.ofNat 64 (pairA 6) := y14 (by decide)
    have site : kgSite4 12 + 4#64 = 0x164c#64 := by decide
    rw [site] at py
    obtain ⟨t1,st1,pt1,rg1,pw⟩ := even_run (base := 0x164c#64) (by omega)
      (sub_at4 code 18 4 (by decide)) py i14 nd
    have st2 := symRun_sound midBlk (sub_at4 code 22 3 (by decide)) t1 (pt1.trans rfl) trivial
    refine ⟨_,st1.trans st2,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp only [Result.toState,SymState.toState_pc,midBlk.res,E.eval]; decide
    · exact rg1.trans (SymState.regsPreserved (clob := [.x14,.x15,.x17]) rfl t1 _) (by decide)
        (by decide)
    · unfold Saved; rw [if_pos (by decide)]
      exact pw.mem_eq (SymState.memEq_of_nil rfl t1 _)
    · simp only [Result.toState,SymState.toState_getReg,midBlk.res,RegFile.get,RegFile.set,E.eval]
      rw [rg1 _ (by decide),y9]
    · intro _
      simp only [Result.toState,SymState.toState_getReg,midBlk.res,RegFile.get,RegFile.set,E.eval,
        BinOp.eval]
      rw [rg1 _ (by decide),i14]
      decide
    · simp only [Result.toState,SymState.toState_getReg,midBlk.res,RegFile.get,RegFile.set,E.eval]
      decide
    · intro _
      simp only [Result.toState,SymState.toState_getReg,midBlk.res,RegFile.get,RegFile.set,E.eval,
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
    by_cases od : c % 2 = 1
    · -- even member
      have site : kgSite4 c + 4#64 = 0x166c#64 := by
        unfold kgSite4; rw [if_neg c12,if_neg e12,if_pos c19,if_pos od]; rfl
      rw [site] at py
      obtain ⟨t,st,pt,rg,pw⟩ := even_run (base := 0x166c#64) (by omega)
        (sub_at4 code 26 4 (by decide)) py i14 nd
      have k : ext4 c = 4 := by unfold ext4; split_ifs <;> omega
      refine ⟨t,k ▸ st,?_,rg.mono (by decide),?_,?_,?_,?_,?_,?_⟩
      · rw [pt]; unfold kgStart4 kgSite4
        split_ifs <;> first | omega | rfl
      · unfold Saved; rw [if_pos (by omega)]
        have : memberIndex (row91 3) c = 0 := by unfold memberIndex; rw [if_neg (by omega),p3]; omega
        rw [pidx,this]; exact pw
      · rw [rg _ (by decide),y9]; exact congrArg (BitVec.ofNat 64) (by omega)
      · intro _
        rw [rg _ (by decide),i14]
        unfold pairIndex; rw [if_neg (by omega),p3,m3]
        congr 2; omega
      · rw [rg _ (by decide),y15]
        congr 1; unfold cnt4; split_ifs <;> omega
      · intro e; omega
      · intro _; exact rg _ (by decide)
    · -- odd member, then the loop control
      have site : kgSite4 c + 4#64 = 0x1680#64 := by
        unfold kgSite4; rw [if_neg c12,if_neg e12,if_pos c19,if_neg od]; rfl
      rw [site] at py
      obtain ⟨t1,st1,pt1,rg1,t14,pw⟩ := odd_run (base := 0x1680#64) (by omega)
        (sub_at4 code 31 7 (by decide)) py i14 nd
      have c15 : t1.getReg .x15 = BitVec.ofNat 64 ((2-(c-14)/2)+1) := by
        rw [rg1 _ (by decide),y15]
        congr 1; unfold cnt4; split_ifs <;> omega
      obtain ⟨t2,st2,pt2,rg2,t15,mt2⟩ := loop_ctl loopP2 rfl (sub_at4 code 38 2 (by decide))
        (pt1.trans rfl) c15 (by omega)
      have mi : memberIndex (row91 3) c = 1 := by unfold memberIndex; rw [if_neg (by omega),p3]; omega
      by_cases e18 : c = 18
      · -- the last absorbing pair falls through to the root count
        subst e18
        have pt2' : t2.pc = 0x16a4#64 := by rw [pt2]; rfl
        have st3 := symRun_sound set3Blk (sub_at4 code 40 1 (by decide)) t2 pt2' trivial
        refine ⟨_,(st1.trans st2).trans st3,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · simp only [Result.toState,SymState.toState_pc,set3Blk.res,E.eval]; decide
        · exact (RegsPreserved.trans (c := .x9 :: .x14 :: .x15 :: walkRegs) rg1 rg2 (by decide)
            (by decide)).trans (SymState.regsPreserved (clob := [.x15]) rfl t2 _) (by decide)
            (by decide)
        · unfold Saved; rw [if_pos (by decide),pidx,mi]
          exact (pw.mem_eq mt2).mem_eq (SymState.memEq_of_nil rfl t2 _)
        · simp only [Result.toState,SymState.toState_getReg,set3Blk.res,RegFile.get,RegFile.set,
            E.eval]
          rw [rg2 _ (by decide),rg1 _ (by decide),y9]
        · intro h; exact absurd h (by decide)
        · simp only [Result.toState,SymState.toState_getReg,set3Blk.res,RegFile.get,RegFile.set,
            E.eval]
          decide
        · intro h; exact absurd h (by decide)
        · intro _
          simp only [Result.toState,SymState.toState_getReg,set3Blk.res,RegFile.get,RegFile.set,
            E.eval]
          rw [rg2 _ (by decide),rg1 _ (by decide)]
      · have k : ext4 c = 7 + 2 := by unfold ext4; split_ifs <;> omega
        refine ⟨t2,k ▸ st1.trans st2,?_,rg1.trans rg2 (by decide) (by decide),?_,?_,?_,?_,?_,?_⟩
        · rw [pt2,if_neg (by omega)]
          unfold kgStart4 kgSite4
          split_ifs <;> first | omega | rfl
        · unfold Saved; rw [if_pos (by omega),pidx,mi]
          exact pw.mem_eq mt2
        · rw [rg2 _ (by decide),rg1 _ (by decide),y9]; exact congrArg (BitVec.ofNat 64) (by omega)
        · intro _
          rw [rg2 _ (by decide),t14]
          unfold pairIndex; rw [if_neg (by omega),p3,m3]
          congr 2; omega
        · rw [t15]
          congr 1; unfold cnt4; split_ifs <;> omega
        · intro e; omega
        · intro _; rw [rg2 _ (by decide),rg1 _ (by decide)]
  · -- roots
    have site : kgSite4 c + 4#64 = 0x16ac#64 := by
      unfold kgSite4; rw [if_neg c12,if_neg e12,if_neg c19]; rfl
    rw [site] at py
    obtain ⟨t1,st1,pt1,rg1,t9,rw1⟩ := root_run (base := 0x16ac#64) (i := c-19) space (by omega)
      (sub_at4 code 42 4 (by decide)) py y9 nd
    have c15 : t1.getReg .x15 = BitVec.ofNat 64 ((21-c)+1) := by
      rw [rg1 _ (by decide),y15]
      congr 1; unfold cnt4; split_ifs <;> omega
    obtain ⟨t,st2,pt,rg2,t15,mt⟩ := loop_ctl loopP3 rfl (sub_at4 code 46 2 (by decide))
      (pt1.trans rfl) c15 (by omega)
    have k : ext4 c = 4 + 2 := by unfold ext4; split_ifs <;> omega
    refine ⟨t,k ▸ st1.trans st2,?_,rg1.trans rg2 (by decide) (by decide),?_,?_,?_,?_,?_,?_⟩
    · rw [pt]
      by_cases e : c = 21
      · subst e; rfl
      · rw [if_neg (by omega)]
        unfold kgStart4 kgSite4
        split_ifs <;> first | omega | rfl
    · unfold Saved; rw [if_neg (by omega),p3]
      exact rw1.mem_eq mt
    · rw [rg2 _ (by decide),t9]; exact congrArg (BitVec.ofNat 64) (by omega)
    · intro h; omega
    · rw [t15]
      congr 1; unfold cnt4; split_ifs <;> omega
    · intro e; omega
    · intro _; rw [rg2 _ (by decide),rg1 _ (by decide)]

/-! ### Chains, the loops and the whole body -/

def charge4 (c : Nat) : ExecCost :=
  let n := (row91 3).top c
  let p := plainAt 3 c
  ⟨10 + stepsPer p*n + ext4 c,10 + cyclesPer p*n + ext4 c,n,n⟩

def total4 : Nat → ExecCost
  | 0 => ⟨0,0,0,0⟩
  | c+1 => (total4 c).add (charge4 c)

theorem piece_run4 {lf src dst c tree : Nat} {s : MachineState} {x : S54F.Sends}
    {v : S54F.Table} (valid : Site tab 3) (space : Space src dst) (hlo : lf < 1024)
    (hc : c < (row91 3).size) (bodies : KgHdrs4 image)
    (call : CodeAt image (kgSite4 c) [kgCall4 c]) (fin : EndOK4 image tab dst c)
    (pc : s.pc = kgSite4 c) (h : At4 tab tree lf src dst x c v s) :
    SimRun image s ((row91 3).walkM (address tree lf) v c ((row91 3).top c)
      ((row91 3).start (row91 3).top c) (x c)) (charge4 c).steps fun t w k =>
      t.pc = kgStart4 (c+1) ∧ At4 tab tree lf src dst x (c+1) (Function.update v c w) t ∧
      RegsPreserved (.x4 :: .x9 :: .x14 :: .x15 :: .x21 :: .x24 :: walkRegs) s t ∧
      MemEqOutside (genRange dst) s t ∧ k = charge4 c := by
  have cl : c < 22 := hc
  obtain ⟨head,rest⟩ := split_code (bodies.body (plainAt 3 c))
  obtain ⟨body,back⟩ := split_code rest
  obtain ⟨u,run,wu,ru,x21u,x24u,mu⟩ := begin_run4 space hc h pc call head
  let a := s.setReg .x4 (kgSite4 c+4#64)
  have ga : GenAtBase tab 3 tree lf src dst x c v (fix4 src lf dst a) :=
    h.gen.congr3 (fun r hr => fix4_setReg _ r hr) (fun _ => rfl)
  have fr : WalkFrame 3 c (fix4 src lf dst a) (fix4 src lf dst u) :=
    ⟨fix4_regs (ru.mono (by decide)),fun j _ => mu j⟩
  have bu : BuffersBase tab 3 tree c v u := bufs_mem (ga.bufs.keep valid fr) (fun _ => rfl)
  have walk := run_chain_x17 3 c valid body (tree := tree) hlo hc ((row91 3).top c) 0
    (Nat.zero_add _) bu wu
  rw [S54F.Row.start,Nat.sub_self]
  have steps : (charge4 c).steps = 9+stepsPer (plainAt 3 c)*(row91 3).top c+(1+ext4 c) := by
    simp only [charge4]; omega
  rw [steps]
  refine (SimRun.steps_then run walk).then_steps_var (M := 1+ext4 c) ?_
  rintro y w _ ⟨_,⟨py,node,fy,rfl,y17⟩,_,rfl⟩ _
  let pc' := kgSite4 c + 4#64
  have rb : Steps image y 1 1 (y.setPC pc') := by
    have retpc : y.getReg .x4 &&& ~~~1#64 = pc' := by
      rw [fy.1 .x4 (by decide),ru .x4 (by decide)]
      change (s.setReg .x4 (kgSite4 c+4#64)).getReg .x4 &&& ~~~1#64 = kgSite4 c + 4#64
      rw [MachineState.getReg_setReg_eq (by decide)]
      exact (kg_checked4 c cl).2.2.1
    have py' : y.pc = next (next (kgTarget4 (plainAt 3 c)) (hdrHead (plainAt 3 c)))
        (loopCode (plainAt 3 c)) := by
      rw [py]; cases plainAt 3 c <;> rfl
    exact retpc ▸ return_step4 back py'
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
  have y15 : (y.setPC pc').getReg .x15 = BitVec.ofNat 64 (cnt4 c) := by
    rw [back' _ (by decide) (by decide)]; exact h.x15
  have y23 : (y.setPC pc').getReg .x23 = BitVec.ofNat 64 tab := by
    rw [back' _ (by decide) (by decide)]
    exact (fix4_reg (src := src) (lf := lf) (dst := dst) (by decide) (by decide) (by decide)
      (by decide) (by decide)).symm.trans h.gen.x23
  obtain ⟨t,st,pt,rg,out,t9,t14,t15,t17a,t17b⟩ :=
    fin (y := y.setPC pc') (x := w ((row91 3).top c)) rfl nd y9 y14 y15 y23
  have fr2 : WalkFrame 3 c (fix4 src lf dst a) (fix4 src lf dst (y.setPC pc')) :=
    ⟨fix4_regs (ray.mono (by decide)),fun j hj => (fy.2 j hj).trans (mu j)⟩
  have gen' : GenAtBase tab 3 tree lf src dst x (c+1) (Function.update v c w)
      (fix4 src lf dst t) :=
    ga.advance valid space hc fr2 (fix4_regs (rg.mono (by decide)))
      (saved_mem out (fun _ => rfl) (fun _ => rfl))
  have tr (r : Reg) (hr : r ∉ .x9 :: .x14 :: .x15 :: walkRegs) : t.getReg r = y.getReg r := by
    rw [rg r hr,MachineState.getReg_setPC]
  refine ⟨_,_,_,le_rfl,rb.trans st,pt,⟨gen',t9,t14,t15,?_,?_,?_,?_⟩,?_,?_,?_⟩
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
    rw [rg r (not_mem_of_sub4 (by decide) hr),back' r (not_mem_of_sub4 (by decide) hr) h4]
  · have m1 : MemEqOutside chRng s (y.setPC pc') := fr2.mem
    exact (m1.mono (fun _ ha r hr => ha r (List.mem_cons_of_mem _ hr))).trans
      (Saved.frame space out hc).1
  · simp only [charge4,ExecCost.add,ExecCost.mk.injEq]; omega

theorem start_site4 {c : Nat} (hc : c < 22) : kgStart4 c = kgSite4 c := by
  unfold kgStart4; rw [if_pos hc]

theorem prefix_run4 {lf src dst tree : Nat} {s : MachineState} {x : S54F.Sends}
    (valid : Site tab 3) (space : Space src dst) (hlo : lf < 1024)
    (bodies : KgHdrs4 image) (code : CodeAt image kgLeaf4 leafCode4)
    (pc : s.pc = kgStart4 0) (h : At4 tab tree lf src dst x 0 (fun _ _ => 0) s)
    (c : Nat) (hc : c ≤ (row91 3).size) :
    SimRun image s ((row91 3).runM (address tree lf) (row91 3).top x c) (total4 c).steps
      fun t v k => t.pc = kgStart4 c ∧ At4 tab tree lf src dst x c v t ∧
        RegsPreserved (.x4 :: .x9 :: .x14 :: .x15 :: .x21 :: .x24 :: walkRegs) s t ∧
        MemEqOutside (genRange dst) s t ∧ k = total4 c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM,show total4 0 = ⟨0,0,0,0⟩ from rfl]
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,h,RegsPreserved.refl _ _,MemEqOutside.refl _ _,rfl⟩
  | succ c ih =>
    have cl : c < 22 := by have := size3; omega
    rw [S54F.Row.runM,show total4 (c+1) = (total4 c).add (charge4 c) from rfl]
    refine ((ih (by omega)).bind (fun t v _ ht _ =>
      simMapBind (piece_run4 valid space hlo (by rw [size3]; exact cl) bodies (call_at4 code c cl)
        (end_ok4 code space c cl) (ht.1.trans (start_site4 cl)) ht.2.1)
        (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,_,r1,m1,rfl⟩,_,⟨w,⟨p,h',r2,m2,rfl⟩,rfl⟩,_,rfl⟩ _
    exact ⟨p,h',r1.trans r2 (fun _ z => z) (fun _ z => z),m1.trans m2,rfl⟩

/-- The chain invariant at the first chain, after `addi x14,x22,0 ; addi x15,x0,6`. -/
theorem setup_run4 {tree lf src dst : Nat} {x : S54F.Sends} {s : MachineState} (hlo : lf < 1024)
    (code : CodeAt image kgLeaf4 leafCode4) (pc : s.pc = kgLeaf4)
    (g : GenAtBase tab 3 tree lf src dst x 0 (fun _ _ => 0) s)
    (x31 : s.getReg .x31 = 0x10000000#64) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = kgStart4 0 ∧ RegsPreserved [.x14,.x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ At4 tab tree lf src dst x 0 (fun _ _ => 0) t := by
  have st := symRun_sound setupBlk (sub_at4 code 0 2 (by decide)) s pc trivial
  have rg : RegsPreserved [.x14,.x15] s (setupBlk.res.toState s) :=
    SymState.regsPreserved rfl s _
  have mt : ∀ a, (setupBlk.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  refine ⟨_,st,?_,rg,mt,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp only [Result.toState,SymState.toState_pc,setupBlk.res,E.eval]; decide
  · refine g.congr4 (fun r hr => ?_) mt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [fix4_reg (by decide) (by decide) (by decide) (by decide) (by decide),rg _ (by decide)]
    · exact g.x9.symm
    · rw [fix4_reg (by decide) (by decide) (by decide) (by decide) (by decide),rg _ (by decide)]
    · rw [fix4_reg (by decide) (by decide) (by decide) (by decide) (by decide),rg _ (by decide)]
    · exact g.x21.symm
    · rw [fix4_reg (by decide) (by decide) (by decide) (by decide) (by decide),rg _ (by decide)]
    · rw [fix4_reg (by decide) (by decide) (by decide) (by decide) (by decide),rg _ (by decide)]
    · exact g.x24.symm
    · rw [fix4_reg (by decide) (by decide) (by decide) (by decide) (by decide),rg _ (by decide)]
    · rw [fix4_reg (by decide) (by decide) (by decide) (by decide) (by decide),rg _ (by decide)]
    · rw [fix4_reg (by decide) (by decide) (by decide) (by decide) (by decide),rg _ (by decide)]
  · rw [rg _ (by decide),g.x9]; rfl
  · intro _
    simp only [Result.toState,SymState.toState_getReg,setupBlk.res,RegFile.get,RegFile.set,E.eval,
      BinOp.eval]
    rw [g.x22]; decide
  · simp only [Result.toState,SymState.toState_getReg,setupBlk.res,RegFile.get,RegFile.set,E.eval]
    decide
  · rw [rg _ (by decide),g.x21]; rfl
  · rw [rg _ (by decide),g.x24,hdr3_zero lf hlo]
  · rw [rg _ (by decide)]; exact x31
  · intro hp; exact absurd hp (by decide)

/-- Entire keygen generation body. Only the two scratch regions and the 72-byte output may
change. `x4` holds the last return address, `x21` the next leaf's starts and `x9` the next leaf's
output; `x14`, `x15` and `x24` are spent. -/
theorem leaf_run4 {lf src dst tree : Nat} {s : MachineState} (valid : Site tab 3)
    {co : List Nat} (space : Space src dst) (hlo : lf < 1024) (bodies : KgHdrs4 image)
    (link : CodeAt image kgLeaf4 leafCode4) (pc : s.pc = kgLeaf4)
    (h : GenAtBase tab 3 tree lf src dst (startOf 3 co lf) 0 (fun _ _ => 0) s)
    (x31 : s.getReg .x31 = 0x10000000#64) :
    SimRun image s (htLeafM ((3 : Fin 4) : Nat) tree lf co false)
      (2 + (total4 (row91 3).size).steps) fun t y k =>
      t.pc = 0x16c4#64 ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase tab 3 tree 0 (fun _ _ => 0) t ∧
      RegsPreserved (.x4 :: .x9 :: .x14 :: .x15 :: .x21 :: .x24 :: walkRegs) s t ∧
      t.getReg .x21 = BitVec.ofNat 64 (src+528) ∧ t.getReg .x9 = BitVec.ofNat 64 (dst+72) ∧
      t.getReg .x31 = 0x10000000#64 ∧ MemEqOutside (genRange dst) s t ∧
      k = (⟨2,2,0,0⟩ : ExecCost).add (total4 (row91 3).size) := by
  obtain ⟨s1,st,p1,r1,m1,h1⟩ := setup_run4 hlo link pc h x31
  rw [generate_eq]
  refine SimRun.steps_then st (simMapBind (prefix_run4 valid space hlo bodies link p1 h1 _ le_rfl) _)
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
theorem leaf_run_keygen4 {image : Image} {s : MachineState}
    {tree lf src dst : Nat} {co : List Nat} (space : Space src dst) (hlo : lf < 1024)
    (bodies : KgHdrs4 image) (link : CodeAt image kgLeaf4 leafCode4) (pc : s.pc = kgLeaf4)
    (h : GenAtBase 0xfff9f0 3 tree lf src dst (startOf 3 co lf) 0 (fun _ _ => 0) s)
    (x31 : s.getReg .x31 = 0x10000000#64) :
    SimRun image s (htLeafM 3 tree lf co false) (2 + (total4 (row91 3).size).steps) fun t y k =>
      t.pc = 0x16c4#64 ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase 0xfff9f0 3 tree 0 (fun _ _ => 0) t ∧
      RegsPreserved (.x4 :: .x9 :: .x14 :: .x15 :: .x21 :: .x24 :: walkRegs) s t ∧
      t.getReg .x21 = BitVec.ofNat 64 (src+528) ∧ t.getReg .x9 = BitVec.ofNat 64 (dst+72) ∧
      t.getReg .x31 = 0x10000000#64 ∧ MemEqOutside (genRange dst) s t ∧
      k = (⟨2,2,0,0⟩ : ExecCost).add (total4 (row91 3).size) :=
  leaf_run4 (tab := 0xfff9f0) (co := co) (by unfold Site; decide) space hlo bodies link pc h x31

theorem leaf_charge4 : (⟨2,2,0,0⟩ : ExecCost).add (total4 (row91 3).size) = ⟨18509,140477,924,924⟩ := by
  decide +kernel

theorem leaf_steps4 : 2 + (total4 (row91 3).size).steps = 18509 := by decide +kernel

end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine

import ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
import ShrincsGolfCandidate.M167_2832.Machine.SgOutline
import ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
import ShrincsGolfCandidate.M167_2832.Machine.SgMilli

/-!
# `M167_2832` BGS Owner Shared Helpers & Round-11 Single-Leaf Step (`SgBgsCommon.lean`)

Provides shared BGS owner predicates (`BgsOwnerCode`, `NodeArrayAt`, `BgsDigsInMem`,
`optActiveWord`, `bgsShapeIdx`, address/header BitVec helpers), the round-11 symbolic blocks,
and the single-leaf step `bbo_r11_one_j` (`63..116`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Section 1: Shared BGS Definitions, Code Bundle, & BitVec Helpers -/

/-- `CodeAt` bundle for `bgs_build_owner` and its four leaf callees in `signImage`. -/
structure BgsOwnerCode (image : Image) : Prop where
  hnc1 : CodeAt image SG_PC_hout_node_c1 CODE_hout_node_c1
  hnm  : RepAt image SG_PC_rep_nodem
  hmm  : CodeAt image SG_PC_hash_merge_m CODE_hash_merge_m
  rc   : CodeAt image SG_PC_run_chain CODE_run_chain
  bbo  : CodeAt image SG_PC_bgs_build_owner CODE_bgs_build_owner
  top2 : CodeAt image SG_PC_bbo_top2 CODE_bbo_top2
  milli : CodeAt image SgMilli.SG_PC_milli SgMilli.CODE_milli
  ld6 : CodeAt image MemPreds.SG_PC_ld6 MemPreds.CODE_ld6
  st3 : CodeAt image SG_PC_st3 MemPreds.CODE_st3

theorem bgsOwnerCode_SG : BgsOwnerCode signImage :=
  ⟨codeAt_SG_hout_node_c1, codeAt_SG_rep_nodem, codeAt_SG_hash_merge_m,
   codeAt_SG_run_chain, codeAt_SG_bgs_build_owner, codeAt_SG_bbo_top2, SgMilli.codeAt_SG_milli,
   MemPreds.codeAt_SG_ld6, MemPreds.codeAt_SG_st3⟩

theorem bgsAccessValid8 {a : Word} (hhi : a.toNat + 8 ≤ MEMORY_BYTES) (hal : a.toNat % 8 = 0) :
    accessValid a 8 = true :=
  accessValid_of_nat a 8 hhi hal

/-- Encode `activeLeaf : Option Nat` into RV64 word (`-1` for `none`, `al` for `some al`). -/
def optActiveWord : Option Nat → Word
  | none => 0xffffffffffffffff#64
  | some al => BitVec.ofNat 64 al

/-- BGS shape index (`0` for `ri = 0`, `2` for `ri = 11`, `1` for `ri ∈ 1..10`). -/
def bgsShapeIdx (ri : Nat) : Nat :=
  if ri = 0 then 0 else if ri = 11 then 2 else 1

theorem bgsShapeIdx_lt3 (ri : Nat) : bgsShapeIdx ri < 3 := by
  unfold bgsShapeIdx; split_ifs <;> decide

theorem bgsRoundL_eq (ri : Nat) : bgsRoundL ri = if ri = 11 then 2 else 4 := rfl

private theorem bgsShapeOf_cap_chk :
    ∀ (ri : Fin 12) (d : Fin 4), d.val < bgsRoundL ri.val →
      ∃ hd' : d.val < (bgsShapeOf (bgsShapeIdx ri.val)).m,
        (bgsShapeOf (bgsShapeIdx ri.val)).caps ⟨d.val, hd'⟩ = bgsRoundCap ri.val d.val := by
  decide

theorem bgsShapeOf_cap_eq (ri d : Nat) (hri : ri < 12) (hd : d < bgsRoundL ri) :
    ∃ hd' : d < (bgsShapeOf (bgsShapeIdx ri)).m,
      (bgsShapeOf (bgsShapeIdx ri)).caps ⟨d, hd'⟩ = bgsRoundCap ri d := by
  have hd4 : d < 4 := by
    have hL : bgsRoundL ri = if ri = 11 then 2 else 4 := rfl
    split_ifs at hL <;> omega
  exact bgsShapeOf_cap_chk ⟨ri, hri⟩ ⟨d, hd4⟩ hd

/-- Contiguous array of `n` 32-byte `Node` slots starting at `base`. -/
def NodeArrayAt (s : MachineState) (base : Word) (n : Nat) (nodes : List Node) : Prop :=
  nodes.length = n ∧ ∀ i < n, NodeAt s (base + BitVec.ofNat 64 (32 * i)) (nodes.getD i 0)

theorem NodeArrayAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {base : Word} {n : Nat} {nodes : List Node}
    (h : NodeArrayAt s base n nodes) (hm : MemEqOutside ranges s t)
    (hhi : base.toNat + 32 * n ≤ MEMORY_BYTES)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ base.toNat ∨ base.toNat + 32 * n ≤ rng.1) :
    NodeArrayAt t base n nodes := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  refine ⟨h.1, fun i hi => ?_⟩
  have haddr : (base + BitVec.ofNat 64 (32 * i)).toNat = base.toNat + 32 * i := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have haddr8 : (base + BitVec.ofNat 64 (32 * i) + 8#64).toNat = base.toNat + 32 * i + 8 := by
    rw [BitVec.toNat_add, haddr, show (8#64 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have haddr16 : (base + BitVec.ofNat 64 (32 * i) + 16#64).toNat = base.toNat + 32 * i + 16 := by
    rw [BitVec.toNat_add, haddr, show (16#64 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact (h.2 i hi).of_memEqOutside hm
    (fun r hr => by rcases hdisj r hr with h1 | h2 <;> [right; left] <;> (rw [haddr]; omega))
    (fun r hr => by rcases hdisj r hr with h1 | h2 <;> [right; left] <;> (rw [haddr8]; omega))
    (fun r hr => by rcases hdisj r hr with h1 | h2 <;> [right; left] <;> (rw [haddr16]; omega))

/-- Array of `n` 64-byte slots at `base`, each with a pair of nodes (offsets 0 and 32): the two depth-0 chain ends of an owner. -/
def PairArrayAt (s : MachineState) (base : Word) (n : Nat) (tops : List (Node × Node)) : Prop :=
  tops.length = n ∧ ∀ i < n,
    NodeAt s (base + BitVec.ofNat 64 (64 * i)) (tops.getD i 0).1 ∧
    NodeAt s (base + BitVec.ofNat 64 (64 * i) + 32#64) (tops.getD i 0).2

theorem PairArrayAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {base : Word} {n : Nat} {tops : List (Node × Node)}
    (h : PairArrayAt s base n tops) (hm : MemEqOutside ranges s t)
    (hhi : base.toNat + 64 * n ≤ MEMORY_BYTES)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ base.toNat ∨ base.toNat + 64 * n ≤ rng.1) :
    PairArrayAt t base n tops := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  refine ⟨h.1, fun i hi => ?_⟩
  have ha : (base + BitVec.ofNat 64 (64 * i)).toNat = base.toNat + 64 * i := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hb : (base + BitVec.ofNat 64 (64 * i) + 32#64).toNat = base.toNat + 64 * i + 32 := by
    rw [BitVec.toNat_add, ha, show (32#64 : Word).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
  have key : ∀ (a : Word) (nd : Node) (o : Nat), o ≤ 32 → a.toNat = base.toNat + 64 * i + o → NodeAt s a nd → NodeAt t a nd := by
    intro a nd o ho ha0 hn
    have ha8 : (a + 8#64).toNat = a.toNat + 8 := by
      rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    have ha16 : (a + 16#64).toNat = a.toNat + 16 := by
      rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    exact hn.of_memEqOutside hm
      (fun r hr => by rcases hdisj r hr with h1 | h2 <;> [right; left] <;> omega)
      (fun r hr => by rcases hdisj r hr with h1 | h2 <;> [right; left] <;> omega)
      (fun r hr => by rcases hdisj r hr with h1 | h2 <;> [right; left] <;> omega)
  exact ⟨key _ _ 0 (by omega) (by omega) (h.2 i hi).1, key _ _ 32 (by omega) hb (h.2 i hi).2⟩

theorem pairArrayAt_nil (s : MachineState) (base : Word) : PairArrayAt s base 0 [] :=
  ⟨rfl, fun _ h => by omega⟩

/-- Append one slot (the form used by the owner loops: `base + 64 * n` is the next out pointer). -/
theorem PairArrayAt.snoc {s : MachineState} {base : Word} {n : Nat} {l : List (Node × Node)} {p : Node × Node}
    (h : PairArrayAt s base n l) (h1 : NodeAt s (base + BitVec.ofNat 64 (64 * n)) p.1)
    (h2 : NodeAt s (base + BitVec.ofNat 64 (64 * n) + 32#64) p.2) :
    PairArrayAt s base (n + 1) (l ++ [p]) := by
  refine ⟨by rw [List.length_append, h.1]; rfl, fun i hi => ?_⟩
  by_cases hlt : i < n
  · have hget : (l ++ [p]).getD i 0 = l.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [h.1]; omega : i < l.length)]
    rw [hget]; exact h.2 i hlt
  · obtain rfl : i = n := by omega
    have hget : (l ++ [p]).getD i 0 = p := by
      simp [List.getD_eq_getElem?_getD, ← h.1]
    rw [hget]; exact ⟨h1, h2⟩

/-- The three words of a node at offset 32, as single offsets. -/
theorem nodeAt_32 {s : MachineState} {a : Word} {nd : Node} (h : NodeAt s (a + 32#64) nd) :
    s.getMem (a + 32#64) = nodeLo0 nd ∧ s.getMem (a + 40#64) = nodeLo1 nd ∧
      s.getMem (a + 48#64) = BitVec.ofNat 64 (nodeHiBit nd) := by
  have h8 : a + 40#64 = a + 32#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  have h16 : a + 48#64 = a + 32#64 + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h8, h16]; exact h

/-- Unranked BGS digits for one round stored at `ADDR_BGS_DIGS[0..m-1]`. -/
def BgsDigsInMem (s : MachineState) (digs : List Nat) (m : Nat) : Prop :=
  digs.length = m ∧ ∀ d < m, s.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)) = BitVec.ofNat 64 (digs.getD d 0)

theorem BgsDigsInMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {digs : List Nat} {m : Nat} (hm4 : m ≤ 4)
    (h : BgsDigsInMem s digs m) (hm : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ 0x1240 ∨ 0x1260 ≤ rng.1) :
    BgsDigsInMem t digs m := by
  refine ⟨h.1, fun d hd => ?_⟩
  have ha : (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)).toNat = 0x1240 + 8 * d := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_DIGS]; omega
  exact (hm _ (fun r hr => by rcases hdisj r hr with h1 | h2 <;> [right; left] <;> (rw [ha]; omega))).trans (h.2 d hd)

theorem bgsWord1_or_eq (pos owner : Nat) (hpos : pos < 2 ^ 40) (how : owner < 2 ^ 16) :
    BitVec.ofNat 64 pos ||| (BitVec.ofNat 64 owner <<< 48) = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
  have h1 : pos < 2 ^ 48 := lt_trans hpos (by decide)
  have h2 : owner * 2 ^ 48 < 2 ^ 64 := by
    have : (2 : Nat) ^ 64 = 2 ^ 16 * 2 ^ 48 := by decide
    rw [this]; exact Nat.mul_lt_mul_of_pos_right how (by decide)
  rw [bv_or_shift_eq_add h1 (by decide) h2]
  unfold bgsWord1
  rw [Nat.mod_eq_of_lt hpos, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt how]

theorem optActiveWord_eq_iff (activeLeaf : Option Nat) (x : Nat) (hx : x < 2 ^ 63)
    (hact : ∀ al, activeLeaf = some al → al < 2 ^ 63) :
    BitVec.ofNat 64 x = optActiveWord activeLeaf ↔ activeLeaf = some x := by
  cases activeLeaf with
  | none =>
    simp only [optActiveWord, reduceCtorEq, iff_false]
    intro h; have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
  | some al =>
    have hal := hact al rfl
    simp only [optActiveWord, Option.some.injEq]
    constructor
    · intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this.symm
    · intro h; subst h; rfl

theorem packHdr0_bgsPrf (p : Nat) (hp : p < 4) :
    (0xb101#64 : Word) ||| (BitVec.ofNat 64 p <<< 16) = packHdr0 TAG_PRF 1 11 p 0 0 0 := by
  have h := packHdr0_or_fields TAG_PRF 1 11 p 0 0 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
  simpa [TAG_PRF, show (((1#64 ||| (1#64 <<< 8)) ||| (11#64 <<< 12)) : Word) = 0xb101#64 from rfl] using h

theorem packHdr0_bgsGuardR11 (lf : Nat) (hlf : lf < 4) :
    (0x2000b300#64 : Word) ||| (BitVec.ofNat 64 lf <<< 16) = packHdr0 0 KIND_BGS_GUARD 11 lf 2 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_GUARD 11 lf 2 0 (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
  have h1 : (0x2000b300#64 : Word) = (0xb300#64 : Word) ||| (2#64 <<< 28) := by decide
  rw [h1, BitVec.or_assoc, BitVec.or_comm (2#64 <<< 28), ← BitVec.or_assoc]
  simpa [KIND_BGS_GUARD, show (((0#64 ||| (3#64 <<< 8)) ||| (11#64 <<< 12)) : Word) = 0xb300#64 from rfl] using h

theorem packHdr0_bgsLeafGL (ri lf : Nat) (hri : ri < 12) (hlf : lf < 16) :
    ((0x400#64 : Word) ||| (BitVec.ofNat 64 ri <<< 12)) ||| (BitVec.ofNat 64 lf <<< 16) =
      packHdr0 0 KIND_BGS_LEAF ri lf 0 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_LEAF ri lf 0 0 (by decide) (by decide) (by omega) (by omega) (by decide) (by decide)
  simpa [KIND_BGS_LEAF, show ((0#64 ||| (4#64 <<< 8)) : Word) = 0x400#64 from rfl] using h

theorem sh_1  : ((1#64 : Word).toNat % 64) = 1 := rfl
theorem sh_2  : ((2#64 : Word).toNat % 64) = 2 := rfl
theorem sh_6  : ((6#64 : Word).toNat % 64) = 6 := rfl
theorem sh_12 : ((12#64 : Word).toNat % 64) = 12 := rfl
theorem sh_16 : ((16#64 : Word).toNat % 64) = 16 := rfl
theorem sh_48 : ((48#64 : Word).toNat % 64) = 48 := rfl

theorem bv_shift5_eq (i : Nat) (hi : i < 2 ^ 58) :
    BitVec.ofNat 64 i <<< 5 = BitVec.ofNat 64 (32 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring

theorem bv_shift6_eq (i : Nat) (hi : i < 2 ^ 57) :
    BitVec.ofNat 64 i <<< 6 = BitVec.ofNat 64 (64 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring

theorem bv_cur_add0  (x : Word) : x + 377344#64 = ADDR_BGS_CUR + x := by rw [BitVec.add_comm]
theorem bv_cur_add8  (x : Word) : x + 377352#64 = ADDR_BGS_CUR + x + 8#64 := by
  rw [show (377352#64 : Word) = ADDR_BGS_CUR + 8#64 from rfl]; abel
theorem bv_cur_add16 (x : Word) : x + 377360#64 = ADDR_BGS_CUR + x + 16#64 := by
  rw [show (377360#64 : Word) = ADDR_BGS_CUR + 16#64 from rfl]; abel

theorem bind_pure_eq_map {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (x : m α) (f : α → β) : (do let a ← x; pure (f a)) = f <$> x := by
  rw [map_eq_bind_pure_comp]; rfl

/-- Memory ranges touched by round-11 leaf generation (single pair `p` or full). -/
def bboR11PRange (sp' : Word) (p : Nat) (hasAct : Bool) : List (Nat × Nat) :=
  if hasAct then [(0x1000, 0x1060), (0x2000, 0x2018), (0x5c200 + 64 * p, 0x5c200 + 64 * p + 64), (sp'.toNat + 120, sp'.toNat + 136)]
  else [(0x1000, 0x1060), (0x5c200 + 64 * p, 0x5c200 + 64 * p + 64), (sp'.toNat + 120, sp'.toNat + 136)]

def bboR11Range (sp' : Word) (hasAct : Bool) : List (Nat × Nat) :=
  if hasAct then [(0x1000, 0x1060), (0x2000, 0x2018), (0x5c200, 0x5c280), (sp'.toNat + 120, sp'.toNat + 136)]
  else [(0x1000, 0x1060), (0x5c200, 0x5c280), (sp'.toNat + 120, sp'.toNat + 136)]

/-- Registers clobbered inside `bbo_r11_j` (preserves `sp, s0..s6`). -/
def bboR11JClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

/-- Registers clobbered inside leaf-gen phases (preserves `sp, s0..s5`, i.e., `x2, x8, x9, x18..x21`). -/
def bboLeafClob : List Reg := .x22 :: bboR11JClob

/-! ### Section 2: Round-11 Symbolic Blocks (`36..121`) -/

def bboR11InitBlk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 24).take 1
def bboR11PrfBlk   : List (BitVec 32) := (CODE_bgs_build_owner.drop 25).take 19
def bboR11PostPBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 45).take 5
private def bboR11J0Blk    : List (BitVec 32) := (CODE_bgs_build_owner.drop 50).take 3
private def bboR11S0Blk    : List (BitVec 32) := (CODE_bgs_build_owner.drop 53).take 5
private def bboR11S1Blk    : List (BitVec 32) := (CODE_bgs_build_owner.drop 58).take 2
private def bboR11JHdrBlk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 60).take 6
private def bboR11Act0Blk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 66).take 10
private def bboR11Act1Blk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 77).take 9
private def bboR11ActJBlk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 87).take 1
private def bboR11FullBlk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 88).take 5
private def bboR11StBlk    : List (BitVec 32) := (CODE_bgs_build_owner.drop 94).take 10
def bboR11PNextBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 104).take 3
def bboR11DoneBlk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 107).take 2

shrincs_block bboR11InitSym  := symRun {} bboR11InitBlk  0x1000#64 4
shrincs_block bboR11PrfSym   := symRun {} bboR11PrfBlk   0x1000#64 24
shrincs_block bboR11PostPSym := symRun {} bboR11PostPBlk 0x1000#64 10
shrincs_block bboR11J0Sym    := symRun {} bboR11J0Blk    0x1000#64 6
shrincs_block bboR11S0Sym    := symRun {} bboR11S0Blk    0x1000#64 8
shrincs_block bboR11S1Sym    := symRun {} bboR11S1Blk    0x1000#64 6
shrincs_block bboR11JHdrSym  := symRun {} bboR11JHdrBlk  0x1000#64 10
shrincs_block bboR11Act0Sym  := symRun {} bboR11Act0Blk  0x1000#64 14
shrincs_block bboR11Act1Sym  := symRun {} bboR11Act1Blk  0x1000#64 14
shrincs_block bboR11ActJSym  := symRun {} bboR11ActJBlk  0x1000#64 4
shrincs_block bboR11FullSym  := symRun {} bboR11FullBlk  0x1000#64 8
shrincs_block bboR11StSym    := symRun {} bboR11StBlk    0x1000#64 14
shrincs_block bboR11PNextSym := symRun {} bboR11PNextBlk 0x1000#64 6
shrincs_block bboR11DoneSym  := symRun {} bboR11DoneBlk  0x1000#64 6

theorem bboIndepR11Init  : allPcIndep bboR11InitBlk  = true := rfl
theorem bboIndepR11Prf   : allPcIndep bboR11PrfBlk   = true := rfl
theorem bboIndepR11PostP : allPcIndep bboR11PostPBlk = true := rfl
private theorem bboIndepR11J0    : allPcIndep bboR11J0Blk    = true := rfl
private theorem bboIndepR11S0    : allPcIndep bboR11S0Blk    = true := rfl
private theorem bboIndepR11S1    : allPcIndep bboR11S1Blk    = true := rfl
private theorem bboIndepR11JHdr  : allPcIndep bboR11JHdrBlk  = true := rfl
private theorem bboIndepR11Act0  : allPcIndep bboR11Act0Blk  = true := rfl
private theorem bboIndepR11Act1  : allPcIndep bboR11Act1Blk  = true := rfl
private theorem bboIndepR11ActJ  : allPcIndep bboR11ActJBlk  = true := rfl
private theorem bboIndepR11Full  : allPcIndep bboR11FullBlk  = true := rfl
private theorem bboIndepR11St    : allPcIndep bboR11StBlk    = true := rfl
theorem bboIndepR11PNext : allPcIndep bboR11PNextBlk = true := rfl
theorem bboIndepR11Done  : allPcIndep bboR11DoneBlk  = true := rfl

theorem bboPresR11Init  : regFilePreserved [.x22] bboR11InitSym.res.st.regs = true := rfl
theorem bboPresR11Prf   : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] bboR11PrfSym.res.st.regs = true := rfl
theorem bboPresR11PostP : regFilePreserved [.x5, .x6, .x23] bboR11PostPSym.res.st.regs = true := rfl
private theorem bboPresR11J0    : regFilePreserved [.x24] bboR11J0Sym.res.st.regs = true := rfl
private theorem bboPresR11S0    : regFilePreserved [.x5, .x10, .x11] bboR11S0Sym.res.st.regs = true := rfl
private theorem bboPresR11S1    : regFilePreserved [.x10, .x11] bboR11S1Sym.res.st.regs = true := rfl
private theorem bboPresR11JHdr  : regFilePreserved [.x5, .x12, .x25] bboR11JHdrSym.res.st.regs = true := rfl
private theorem bboPresR11Act0  : regFilePreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17, .x26, .x27] bboR11Act0Sym.res.st.regs = true := rfl
private theorem bboPresR11Act1  : regFilePreserved [.x5, .x13, .x14, .x15, .x16, .x17] bboR11Act1Sym.res.st.regs = true := rfl
private theorem bboPresR11ActJ  : regFilePreserved [] bboR11ActJSym.res.st.regs = true := rfl
private theorem bboPresR11Full  : regFilePreserved [.x13, .x14, .x15, .x16, .x17] bboR11FullSym.res.st.regs = true := rfl
private theorem bboPresR11St    : regFilePreserved [.x5, .x6, .x23] bboR11StSym.res.st.regs = true := rfl
theorem bboPresR11PNext : regFilePreserved [.x5, .x22] bboR11PNextSym.res.st.regs = true := rfl
theorem bboPresR11Done  : regFilePreserved [.x22] bboR11DoneSym.res.st.regs = true := rfl

theorem bboMemR11Init  : bboR11InitSym.res.st.mem  = [] := rfl
private theorem bboMemR11J0    : bboR11J0Sym.res.st.mem    = [] := rfl
private theorem bboMemR11S0    : bboR11S0Sym.res.st.mem    = [] := rfl
private theorem bboMemR11S1    : bboR11S1Sym.res.st.mem    = [] := rfl
private theorem bboMemR11JHdr  : bboR11JHdrSym.res.st.mem  = [] := rfl
private theorem bboMemR11Act0  : bboR11Act0Sym.res.st.mem  = [] := rfl
private theorem bboMemR11ActJ  : bboR11ActJSym.res.st.mem  = [] := rfl
private theorem bboMemR11Full  : bboR11FullSym.res.st.mem  = [] := rfl
theorem bboMemR11PNext : bboR11PNextSym.res.st.mem = [] := rfl
theorem bboMemR11Done  : bboR11DoneSym.res.st.mem  = [] := rfl

/-! ### Section 3: Round-11 Single-Leaf Step (`bbo_r11_j`, insns `63..116`) -/

private theorem bbo_r11_store_step {image : Image} (hc : BgsOwnerCode image)
    (lf j : Nat) (hlf : lf < 4) (hj : j < 2) (nd : Node)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + 0x178#64)
    (h10 : s.getReg .x10 = nodeLo0 nd)
    (h11 : s.getReg .x11 = nodeLo1 nd)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 j)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 lf) :
    ∃ t : MachineState,
      Steps image s 10 10 t ∧
      t.pc = SG_PC_bgs_build_owner + (if j = 0 then 0xc8#64 else 0x1a0#64) ∧
      t.getReg .x23 = BitVec.ofNat 64 (j + 1) ∧
      RegsPreserved [.x5, .x6, .x23] s t ∧
      MemEqOutside [(0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s t ∧
      NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf)) nd := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_bgs_build_owner
  have hlf32 : BitVec.ofNat 64 lf <<< 5 = BitVec.ofNat 64 (32 * lf) := bv_shift5_eq lf (by omega)
  have hcur : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf)).toNat = 0x5c200 + 32 * lf := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_CUR]; omega
  have hcur8 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf) + 8#64).toNat = 0x5c200 + 32 * lf + 8 := by
    rw [BitVec.toNat_add, hcur]; simp; omega
  have hcur16 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf) + 16#64).toNat = 0x5c200 + 32 * lf + 16 := by
    rw [BitVec.toNat_add, hcur]; simp; omega
  have hblk := symRun_reloc bboR11StSym bboIndepR11St (CodeAt.sub hc.bbo 94 10 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, bboR11StSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sh_5, h24, hlf32, bv_cur_add0, bv_cur_add8, bv_cur_add16]
        exact ⟨bgsAccessValid8 (by rw [hcur16]; omega) (by rw [hcur16]; omega),
               bgsAccessValid8 (by rw [hcur8]; omega) (by rw [hcur8]; omega),
               bgsAccessValid8 (by rw [hcur]; omega) (by rw [hcur]; omega)⟩)
  set t := bboR11StSym.res.st.toState s (bboR11StSym.res.pc.eval s + ((base + 0x178#64) - 0x1000#64))
  have hj1 : s.getReg .x23 + 1#64 = BitVec.ofNat 64 (j + 1) := by
    rw [h23, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hpc_t : t.pc = base + (if j = 0 then 0xc8#64 else 0x1a0#64) := by
    rw [SymState.toState_pc]; dsimp only [bboR11StSym.res]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hj1]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x178#64 0xf50#64 0xc8#64 (by decide)
    · rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hj1]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off base 0x178#64 0x1028#64 0x1a0#64 (by decide)
  have hm_t : MemEqOutside [(0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s t := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboR11StSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval, BinOp.eval]
      rw [sh_5, h24, hlf32]
      first | rw [bv_cur_add16] | rw [bv_cur_add8] | rw [bv_cur_add0]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;>
        (dsimp only at h; (first | rw [hcur16] at h | rw [hcur8] at h | rw [hcur] at h); omega))
  have hnd : NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf)) nd := by
    have hne1 : ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf) ≠ ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf) + 16#64 :=
      fun h => by have := congrArg BitVec.toNat h; rw [hcur, hcur16] at this; omega
    have hne2 : ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf) ≠ ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf) + 8#64 :=
      fun h => by have := congrArg BitVec.toNat h; rw [hcur, hcur8] at this; omega
    have hne3 : ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf) + 8#64 ≠ ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf) + 16#64 :=
      fun h => by have := congrArg BitVec.toNat h; rw [hcur8, hcur16] at this; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [bboR11StSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, h24, hlf32, bv_cur_add16]; exact hne1),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, h24, hlf32, bv_cur_add8]; exact hne2),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, h24, hlf32, bv_cur_add0])]
      exact h10
    · rw [SymState.toState_getMem]; dsimp only [bboR11StSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, h24, hlf32, bv_cur_add16]; exact hne3),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, h24, hlf32, bv_cur_add8])]
      exact h11
    · rw [SymState.toState_getMem]; dsimp only [bboR11StSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, h24, hlf32, bv_cur_add16])]
      exact h12
  refine ⟨t, hblk, hpc_t, ?_, regsPreserved_of_sym bboPresR11St s _, hm_t, hnd⟩
  rw [SymState.toState_getReg]; dsimp only [bboR11StSym.res, RegFile.get, E.eval, BinOp.eval]; exact hj1

/-- Run one `bbo_r11_j` iteration (`j ∈ {0, 1}`, `lf = 2*p + j`), executing `bgsGuardWithSave`
    with `cap = capL 2 = 19`, writing `ADDR_BGS_CUR[lf]` and (if `activeLeaf = some lf`) `ADDR_NARR[0]`. -/
theorem bbo_r11_one_j {image : Image} (hc : BgsOwnerCode image)
    (pos owner p j d2 : Nat) (activeLeaf : Option Nat) (seed : BitVec 128)
    (hpos : pos < 2 ^ 40) (how : owner < 256) (hp : p < 2) (hj : j < 2) (hd2 : d2 ≤ 19)
    (hact : ∀ al, activeLeaf = some al → al < 4)
    (sp' : Word) (hsp8 : sp'.toNat % 8 = 0) (hspLo : 0xf0000 ≤ sp'.toNat) (hspHi : sp'.toNat + 144 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + 0xc8#64)
    (hsp : s.getReg .x2 = sp')
    (h19 : s.getReg .x19 = optActiveWord activeLeaf)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (h22 : s.getReg .x22 = BitVec.ofNat 64 p)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 j)
    (hseed : if j = 0 then s.getMem ADDR_HOUT = seed.extractLsb' 0 64 ∧ s.getMem (ADDR_HOUT + 8#64) = seed.extractLsb' 64 64
             else s.getMem (sp' + 120#64) = seed.extractLsb' 0 64 ∧ s.getMem (sp' + 128#64) = seed.extractLsb' 64 64)
    (hd2mem : activeLeaf = some (2 * p + j) → s.getMem (ADDR_BGS_DIGS + 16#64) = BitVec.ofNat 64 d2) :
    let lf := 2 * p + j
    let save := if activeLeaf = some lf then some d2 else none
    SimRun image s (bgsGuardWithSave pos 11 owner 2 lf (capL 2) save (seedNode seed))
      545
      (fun t res c =>
        t.pc = SG_PC_bgs_build_owner + (if j = 0 then 0xc8#64 else 0x1a0#64) ∧
        t.getReg .x23 = BitVec.ofNat 64 (j + 1) ∧
        RegsPreserved bboR11JClob s t ∧
        MemEqOutside (if activeLeaf = some lf then [(0x1000, 0x1060), (0x2000, 0x2018), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)]
                      else [(0x1000, 0x1060), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)]) s t ∧
        NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf)) res.1 ∧
        (∀ g, res.2 = some g → NodeAt t ADDR_NARR g) ∧
        (activeLeaf ≠ some lf → res.2 = none) ∧
        (activeLeaf = some lf → res.2.isSome = true) ∧
        c.steps ≤ 545 ∧
        c.cycles ≤ 545 + 20 * ORACLE_QUERY_RISCV_CYCLES) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_bgs_build_owner
  set lf := 2 * p + j
  have hlf4 : lf < 4 := by omega
  -- 1. bboR11J0 (`63..65`) + seed load (`66..70` or `71..72`) -> reach `73` (`+0x124`)
  have hblkJ0 := symRun_reloc bboR11J0Sym bboIndepR11J0 (CodeAt.sub hc.bbo 50 3 (by decide)) s hpc (by trivial)
  set s1 := bboR11J0Sym.res.st.toState s (bboR11J0Sym.res.pc.eval s + ((base + 0xc8#64) - 0x1000#64))
  have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bboMemR11J0 s _
  have hs1pr : RegsPreserved [.x24] s s1 := regsPreserved_of_sym bboPresR11J0 s _
  have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 lf := by
    rw [SymState.toState_getReg]; dsimp only [bboR11J0Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sh_1, h22, h23]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨stS, cycS, s2, hstS, hstS_le, hcycS_le, hs2pc, hs2pr, hs2m, hs2_10, hs2_11, hs2_24⟩ :
      ∃ stS cycS s2, Steps image s stS cycS s2 ∧ stS ≤ 8 ∧ cycS ≤ 8 ∧
        s2.pc = base + 0xf0#64 ∧ RegsPreserved [.x5, .x10, .x11, .x24] s s2 ∧
        MemEqOutside [] s s2 ∧
        s2.getReg .x10 = seed.extractLsb' 0 64 ∧ s2.getReg .x11 = seed.extractLsb' 64 64 ∧
        s2.getReg .x24 = BitVec.ofNat 64 lf := by
    rcases (show j = 0 ∨ j = 1 by omega) with hj0 | hj1
    · rw [if_pos hj0] at hseed
      have hs1pc : s1.pc = base + 0xd4#64 := by
        rw [SymState.toState_pc]; dsimp only [bboR11J0Sym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h23, hj0]; rfl)]
        dsimp only [E.eval]; exact bv_reloc_off base 0xc8#64 0x100c#64 0xd4#64 (by decide)
      have hblkS0 := symRun_reloc bboR11S0Sym bboIndepR11S0 (CodeAt.sub hc.bbo 53 5 (by decide)) s1 hs1pc
        (by dsimp only [Result.obligs, Oblig.all, bboR11S0Sym.res, Oblig.holds, Addr.eval, E.eval])
      set s2 := bboR11S0Sym.res.st.toState s1 (bboR11S0Sym.res.pc.eval s1 + ((base + 0xd4#64) - 0x1000#64))
      have hs2pr1 : RegsPreserved [.x5, .x10, .x11] s1 s2 := regsPreserved_of_sym bboPresR11S0 s1 _
      refine ⟨_, _, s2, hblkJ0.trans hblkS0, by dsimp only [bboR11J0Sym.res, bboR11S0Sym.res]; decide,
        by dsimp only [bboR11J0Sym.res, bboR11S0Sym.res]; decide,
        by rw [SymState.toState_pc]; dsimp only [bboR11S0Sym.res, E.eval]; exact bv_reloc_off base 0xd4#64 0x101c#64 0xf0#64 (by decide),
        (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide)),
        hs1m.trans (memEqOutside_of_sym_empty bboMemR11S0 s1 _),
        by rw [SymState.toState_getReg]; dsimp only [bboR11S0Sym.res, RegFile.get, E.eval, Addr.eval]
           rw [hs1m _ (by simp)]; exact hseed.1,
        by rw [SymState.toState_getReg]; dsimp only [bboR11S0Sym.res, RegFile.get, E.eval, Addr.eval]
           rw [hs1m _ (by simp)]; exact hseed.2,
        (hs2pr1 .x24 (by simp)).trans hs1_24⟩
    · rw [if_neg (by omega : j ≠ 0)] at hseed
      have hs1pc : s1.pc = base + 0xe8#64 := by
        rw [SymState.toState_pc]; dsimp only [bboR11J0Sym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h23, hj1]; rfl)]
        dsimp only [E.eval]; exact bv_reloc_off base 0xc8#64 0x1020#64 0xe8#64 (by decide)
      have hs1_sp : s1.getReg .x2 = sp' := (hs1pr .x2 (by simp)).trans hsp
      have hsp120 : (sp' + 120#64).toNat = sp'.toNat + 120 := by
        rw [BitVec.toNat_add, show (120#64 : Word).toNat = 120 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hsp128 : (sp' + 128#64).toNat = sp'.toNat + 128 := by
        rw [BitVec.toNat_add, show (128#64 : Word).toNat = 128 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hblkS1 := symRun_reloc bboR11S1Sym bboIndepR11S1 (CodeAt.sub hc.bbo 58 2 (by decide)) s1 hs1pc
        (by dsimp only [Result.obligs, Oblig.all, bboR11S1Sym.res, Oblig.holds, Addr.eval, E.eval]
            rw [hs1_sp]
            exact ⟨bgsAccessValid8 (by rw [hsp128]; omega) (by rw [hsp128]; omega),
                   bgsAccessValid8 (by rw [hsp120]; omega) (by rw [hsp120]; omega)⟩)
      set s2 := bboR11S1Sym.res.st.toState s1 (bboR11S1Sym.res.pc.eval s1 + ((base + 0xe8#64) - 0x1000#64))
      have hs2pr1 : RegsPreserved [.x10, .x11] s1 s2 := regsPreserved_of_sym bboPresR11S1 s1 _
      refine ⟨_, _, s2, hblkJ0.trans hblkS1, by dsimp only [bboR11J0Sym.res, bboR11S1Sym.res]; decide,
        by dsimp only [bboR11J0Sym.res, bboR11S1Sym.res]; decide,
        by rw [SymState.toState_pc]; dsimp only [bboR11S1Sym.res, E.eval]; exact bv_reloc_off base 0xe8#64 0x1008#64 0xf0#64 (by decide),
        (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide)),
        hs1m.trans (memEqOutside_of_sym_empty bboMemR11S1 s1 _),
        by rw [SymState.toState_getReg]; dsimp only [bboR11S1Sym.res, RegFile.get, E.eval, Addr.eval]
           rw [hs1_sp, hs1m _ (by simp)]; exact hseed.1,
        by rw [SymState.toState_getReg]; dsimp only [bboR11S1Sym.res, RegFile.get, E.eval, Addr.eval]
           rw [hs1_sp, hs1m _ (by simp)]; exact hseed.2,
        (hs2pr1 .x24 (by simp)).trans hs1_24⟩
  -- 2. bboR11JHdr (`73..78`)
  have hblkHdr := symRun_reloc bboR11JHdrSym bboIndepR11JHdr (CodeAt.sub hc.bbo 60 6 (by decide)) s2 hs2pc (by trivial)
  set s3 := bboR11JHdrSym.res.st.toState s2 (bboR11JHdrSym.res.pc.eval s2 + ((base + 0xf0#64) - 0x1000#64))
  have hs3m : MemEqOutside [] s s3 := hs2m.trans (memEqOutside_of_sym_empty bboMemR11JHdr s2 _)
  have hs3pr2 : RegsPreserved [.x5, .x12, .x25] s2 s3 := regsPreserved_of_sym bboPresR11JHdr s2 _
  have hs3pr : RegsPreserved [.x5, .x10, .x11, .x12, .x24, .x25] s s3 :=
    (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
  obtain ⟨hsd0, hsd1, hsd2⟩ := seedNode_parts seed
  have hs3_10 : s3.getReg .x10 = nodeLo0 (seedNode seed) := (hs3pr2 .x10 (by simp)).trans (hs2_10.trans hsd0.symm)
  have hs3_11 : s3.getReg .x11 = nodeLo1 (seedNode seed) := (hs3pr2 .x11 (by simp)).trans (hs2_11.trans hsd1.symm)
  have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (seedNode seed)) := by
    rw [hsd2, SymState.toState_getReg]; rfl
  have hs3_25 : s3.getReg .x25 = packHdr0 0 KIND_BGS_GUARD 11 lf 2 0 0 := by
    rw [SymState.toState_getReg]; dsimp only [bboR11JHdrSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sh_16, hs2_24]; exact packHdr0_bgsGuardR11 lf hlf4
  have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := (hs3pr .x20 (by simp)).trans h20
  have hs3_23 : s3.getReg .x23 = BitVec.ofNat 64 j := (hs3pr .x23 (by simp)).trans h23
  have hs3_24 : s3.getReg .x24 = BitVec.ofNat 64 lf := (hs3pr2 .x24 (by simp)).trans hs2_24
  have hs2_19 : s2.getReg .x19 = optActiveWord activeLeaf := (hs2pr .x19 (by simp)).trans h19
  have hchain_eq : ∀ st steps nd,
      chainIdeal KIND_BGS_GUARD 11 lf 2 (bgsWord1 pos 0 owner) true st steps nd =
      bgsGuardChainM pos 11 owner 2 lf st steps nd := fun st steps nd => by
    have h := chainIdeal_eq_bgsGuardChainM pos 11 owner 2 lf steps st nd
    simpa using h
  by_cases hhit : activeLeaf = some lf
  · -- Branch A: activeLeaf = some lf (save guard at NARR[0])
    simp only [hhit, ↓reduceIte, bgsGuardWithSave, capL]
    have hs3pc : s3.pc = base + 0x108#64 := by
      rw [SymState.toState_pc]; dsimp only [bboR11JHdrSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_24, hs2_19, hhit]; simp [optActiveWord])]
      dsimp only [E.eval]; exact bv_reloc_off base 0xf0#64 0x1018#64 0x108#64 (by decide)
    -- bboR11Act0 (`79..88`)
    have hblkA0 := symRun_reloc bboR11Act0Sym bboIndepR11Act0 (CodeAt.sub hc.bbo 66 10 (by decide)) s3 hs3pc
      (by dsimp only [Result.obligs, Oblig.all, bboR11Act0Sym.res, Oblig.holds, Addr.eval, E.eval])
    set s4 := bboR11Act0Sym.res.st.toState s3 (bboR11Act0Sym.res.pc.eval s3 + ((base + 0x108#64) - 0x1000#64))
    have hs4pc : s4.pc = base + 0x130#64 := by
      rw [SymState.toState_pc]; dsimp only [bboR11Act0Sym.res, E.eval]
      exact bv_reloc_off base 0x108#64 0x1028#64 0x130#64 (by decide)
    have hs4m : MemEqOutside [] s s4 := hs3m.trans (memEqOutside_of_sym_empty bboMemR11Act0 s3 _)
    have hs4pr3 : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17, .x26, .x27] s3 s4 :=
      regsPreserved_of_sym bboPresR11Act0 s3 _
    have hs4pr : RegsPreserved bboR11JClob s s4 := (hs3pr.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide))
    have hd2_4688 : s.getMem 4688#64 = BitVec.ofNat 64 d2 := hd2mem hhit
    have hs4_26 : s4.getReg .x26 = BitVec.ofNat 64 d2 := by
      rw [SymState.toState_getReg]; dsimp only [bboR11Act0Sym.res, RegFile.get, E.eval, Addr.eval]
      rw [hs3m _ (by simp)]; exact hd2_4688
    have hs4_27 : s4.getReg .x27 = BitVec.ofNat 64 (19 - d2) := by
      rw [SymState.toState_getReg]; dsimp only [bboR11Act0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [hs3m _ (by simp), hd2_4688, show (19#64 : Word) = BitVec.ofNat 64 19 from rfl, bv_ofNat_sub hd2 (by decide)]
    -- jal ra, run_chain (`89`)
    have hcall1 := Steps.of_jal_ra (by rw [CodeAt.fetch_at hc.bbo 76 0x9bcff0ef#32 rfl s4 hs4pc]; rfl :
      fetch image s4 = some (.base (.JAL .x1 0x1ff1bc#21)))
    set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 0x1ff1bc#21)
    have hs5pc : s5.pc = SG_PC_run_chain := by change s4.pc + signExtend21 0x1ff1bc#21 = _; rw [hs4pc]; decide
    have hs5_ra : s5.getReg .x1 = base + 0x134#64 := by change s4.pc + 4#64 = _; rw [hs4pc]; decide
    have hs5_r : ∀ r : Reg, r ≠ .x1 → s5.getReg r = s4.getReg r := fun r hr => by
      change ((s4.setReg .x1 _).setPC _).getReg r = _; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
    have hrc1 := runChain_spec hc.rc s5 hs5pc KIND_BGS_GUARD 11 lf 2 (bgsWord1 pos 0 owner) 0 (19 - d2) true (seedNode seed) (by omega)
      ((hs5_r .x10 (by decide)).trans ((hs4pr3 .x10 (by simp)).trans hs3_10))
      ((hs5_r .x11 (by decide)).trans ((hs4pr3 .x11 (by simp)).trans hs3_11))
      ((hs5_r .x12 (by decide)).trans ((hs4pr3 .x12 (by simp)).trans hs3_12))
      ((hs5_r .x13 (by decide)).trans (by rw [SymState.toState_getReg]; dsimp only [bboR11Act0Sym.res, RegFile.get, E.eval]; exact hs3_25))
      ((hs5_r .x14 (by decide)).trans (by rw [SymState.toState_getReg]; dsimp only [bboR11Act0Sym.res, RegFile.get, E.eval]; exact hs3_20))
      ((hs5_r .x15 (by decide)).trans (by rw [SymState.toState_getReg]; rfl))
      ((hs5_r .x16 (by decide)).trans (by rw [SymState.toState_getReg]; dsimp only [bboR11Act0Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
                                          rw [hs3m _ (by simp), hd2_4688, show (19#64 : Word) = BitVec.ofNat 64 19 from rfl, bv_ofNat_sub hd2 (by decide)]))
      ((hs5_r .x17 (by decide)).trans (by rw [SymState.toState_getReg]; rfl))
    rw [hchain_eq] at hrc1
    have hrun1 := SimRun.steps_then (((hstS.trans hblkHdr).trans hblkA0).trans hcall1) hrc1
    -- Bind mid -> bboR11Act1 (`90..98`) + run_chain (`99`) + j (`100`) + bboR11St (`107..116`)
    have hrun2 := hrun1.bind
      (ideal₂ := fun mid => do
        let e ← bgsGuardChainM pos 11 owner 2 lf (19 - d2) d2 mid
        pure (e, some mid))
      (m₂ := 9 + 1 + (26 + 19 * d2) + 1 + 10)
      (P₂ := fun _ mid _ t res c2 =>
        t.pc = base + (if j = 0 then 0xc8#64 else 0x1a0#64) ∧
        t.getReg .x23 = BitVec.ofNat 64 (j + 1) ∧
        RegsPreserved bboR11JClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x2000, 0x2018), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s t ∧
        NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf)) res.1 ∧
        res.2 = some mid ∧
        NodeAt t ADDR_NARR mid ∧
        c2.steps ≤ 47 + 19 * d2 ∧
        c2.cycles ≤ 47 + (21 + ORACLE_QUERY_RISCV_CYCLES) * d2)
      (fun s6 mid _ hP1 _ => by
        obtain ⟨c1', ⟨hs6pc', hs6_10, hs6_11, hs6_12, hs6pr5, hs6m5, _, _, _, _⟩, _, rfl⟩ := hP1
        have hs6pc : s6.pc = base + 0x134#64 := by rw [hs6pc', hs5_ra]; decide
        have hs6pr : RegsPreserved bboR11JClob s s6 :=
          hs4pr.sgComp ((fun r hr => (hs6pr5 r (by rcases (show r ∉ bboR11JClob from hr) with h; intro hm; exact h (by simp [runChainClob] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))).trans
            (hs5_r r (fun h => hr (by subst h; decide)))))
        have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := (hs6pr .x20 (by decide)).trans h20
        have hs6_23 : s6.getReg .x23 = BitVec.ofNat 64 j := (hs6pr5 .x23 (by decide)).trans ((hs5_r .x23 (by decide)).trans ((hs4pr3 .x23 (by simp)).trans hs3_23))
        have hs6_24 : s6.getReg .x24 = BitVec.ofNat 64 lf := (hs6pr5 .x24 (by decide)).trans ((hs5_r .x24 (by decide)).trans ((hs4pr3 .x24 (by simp)).trans hs3_24))
        have hs6_25 : s6.getReg .x25 = packHdr0 0 KIND_BGS_GUARD 11 lf 2 0 0 := (hs6pr5 .x25 (by decide)).trans ((hs5_r .x25 (by decide)).trans ((hs4pr3 .x25 (by simp)).trans hs3_25))
        have hs6_26 : s6.getReg .x26 = BitVec.ofNat 64 d2 := (hs6pr5 .x26 (by decide)).trans ((hs5_r .x26 (by decide)).trans hs4_26)
        have hs6_27 : s6.getReg .x27 = BitVec.ofNat 64 (19 - d2) := (hs6pr5 .x27 (by decide)).trans ((hs5_r .x27 (by decide)).trans hs4_27)
        have hs6m : MemEqOutside hashBufRange s s6 := (sgMemEq_nil_weaken hs4m).trans hs6m5
        -- bboR11Act1 (`90..98`)
        have hblkA1 := symRun_reloc bboR11Act1Sym bboIndepR11Act1 (CodeAt.sub hc.bbo 77 9 (by decide)) s6 hs6pc
          (by dsimp only [Result.obligs, Oblig.all, bboR11Act1Sym.res, Oblig.holds, Addr.eval, E.eval])
        set s7 := bboR11Act1Sym.res.st.toState s6 (bboR11Act1Sym.res.pc.eval s6 + ((base + 0x134#64) - 0x1000#64))
        have hs7pc : s7.pc = base + 0x158#64 := by
          rw [SymState.toState_pc]; dsimp only [bboR11Act1Sym.res, E.eval]
          exact bv_reloc_off base 0x134#64 0x1024#64 0x158#64 (by decide)
        have hs7pr6 : RegsPreserved [.x5, .x13, .x14, .x15, .x16, .x17] s6 s7 := regsPreserved_of_sym bboPresR11Act1 s6 _
        have hs7m6 : MemEqOutside [(0x2000, 0x2018)] s6 s7 := by
          apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bboR11Act1Sym.res] at hkv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;> (
            dsimp only [Addr.eval, E.eval]; intro heq; subst heq
            rcases ha _ (List.mem_cons_self ..) with h | h <;> simp at h)
        have hs7_narr : NodeAt s7 ADDR_NARR mid := by
          refine ⟨?_, ?_, ?_⟩
          · rw [SymState.toState_getMem]; dsimp only [bboR11Act1Sym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
                sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
                sgMemEval_cons_eq (by rfl)]; exact hs6_10
          · rw [SymState.toState_getMem]; dsimp only [bboR11Act1Sym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
                sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; exact hs6_11
          · rw [SymState.toState_getMem]; dsimp only [bboR11Act1Sym.res]
            rw [sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; exact hs6_12
        -- jal ra, run_chain (`99`)
        have hcall2 := Steps.of_jal_ra (by rw [CodeAt.fetch_at hc.bbo 86 0x994ff0ef#32 rfl s7 hs7pc]; rfl :
          fetch image s7 = some (.base (.JAL .x1 0x1ff194#21)))
        set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 0x1ff194#21)
        have hs8pc : s8.pc = SG_PC_run_chain := by change s7.pc + signExtend21 0x1ff194#21 = _; rw [hs7pc]; decide
        have hs8_ra : s8.getReg .x1 = base + 0x15c#64 := by change s7.pc + 4#64 = _; rw [hs7pc]; decide
        have hs8_r : ∀ r : Reg, r ≠ .x1 → s8.getReg r = s7.getReg r := fun r hr => by
          change ((s7.setReg .x1 _).setPC _).getReg r = _; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
        have hrc2 := runChain_spec hc.rc s8 hs8pc KIND_BGS_GUARD 11 lf 2 (bgsWord1 pos 0 owner) (19 - d2) d2 true mid (by omega)
          ((hs8_r .x10 (by decide)).trans ((hs7pr6 .x10 (by simp)).trans hs6_10))
          ((hs8_r .x11 (by decide)).trans ((hs7pr6 .x11 (by simp)).trans hs6_11))
          ((hs8_r .x12 (by decide)).trans ((hs7pr6 .x12 (by simp)).trans hs6_12))
          ((hs8_r .x13 (by decide)).trans (by rw [SymState.toState_getReg]; dsimp only [bboR11Act1Sym.res, RegFile.get, E.eval]; exact hs6_25))
          ((hs8_r .x14 (by decide)).trans (by rw [SymState.toState_getReg]; dsimp only [bboR11Act1Sym.res, RegFile.get, E.eval]; exact hs6_20))
          ((hs8_r .x15 (by decide)).trans (by rw [SymState.toState_getReg]; dsimp only [bboR11Act1Sym.res, RegFile.get, E.eval]; exact hs6_27))
          ((hs8_r .x16 (by decide)).trans (by rw [SymState.toState_getReg]; dsimp only [bboR11Act1Sym.res, RegFile.get, E.eval]; exact hs6_26))
          ((hs8_r .x17 (by decide)).trans (by rw [SymState.toState_getReg]; rfl))
        rw [hchain_eq] at hrc2
        have hrc2_p := (SimRun.steps_then (hblkA1.trans hcall2) hrc2).map (fun e => (e, some mid))
        have hfin := hrc2_p.then_steps_var (M := 11)
          (Q := fun t res c2 =>
            t.pc = base + (if j = 0 then 0xc8#64 else 0x1a0#64) ∧
            t.getReg .x23 = BitVec.ofNat 64 (j + 1) ∧
            RegsPreserved bboR11JClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (0x2000, 0x2018), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s t ∧
            NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf)) res.1 ∧
            res.2 = some mid ∧
            NodeAt t ADDR_NARR mid ∧
            c2.steps ≤ 47 + 19 * d2 ∧
            c2.cycles ≤ 47 + (21 + ORACLE_QUERY_RISCV_CYCLES) * d2)
          (fun s9 res c9 hP9 _ => by
            obtain ⟨e, ⟨c9', ⟨hs9pc', hs9_10, hs9_11, hs9_12, hs9pr8, hs9m8, hst9, hcyc9, _, _⟩, _, rfl⟩, rfl⟩ := hP9
            have hs9pc : s9.pc = base + 0x15c#64 := by rw [hs9pc', hs8_ra]; decide
            have hblkJ := symRun_reloc bboR11ActJSym bboIndepR11ActJ (CodeAt.sub hc.bbo 87 1 (by decide)) s9 hs9pc (by trivial)
            set s10 := bboR11ActJSym.res.st.toState s9 (bboR11ActJSym.res.pc.eval s9 + ((base + 0x15c#64) - 0x1000#64))
            have hs10pc : s10.pc = base + 0x178#64 := by
              rw [SymState.toState_pc]; dsimp only [bboR11ActJSym.res, E.eval]
              exact bv_reloc_off base 0x15c#64 0x101c#64 0x178#64 (by decide)
            have hs10pr9 : RegsPreserved [] s9 s10 := regsPreserved_of_sym bboPresR11ActJ s9 _
            have hs10m9 : MemEqOutside [] s9 s10 := memEqOutside_of_sym_empty bboMemR11ActJ s9 _
            have hs9_23 : s9.getReg .x23 = BitVec.ofNat 64 j := (hs9pr8 .x23 (by decide)).trans ((hs8_r .x23 (by decide)).trans ((hs7pr6 .x23 (by simp)).trans hs6_23))
            have hs9_24 : s9.getReg .x24 = BitVec.ofNat 64 lf := (hs9pr8 .x24 (by decide)).trans ((hs8_r .x24 (by decide)).trans ((hs7pr6 .x24 (by simp)).trans hs6_24))
            obtain ⟨t, hstSt, htpc, ht23, htpr10, htm10, htnd⟩ :=
              bbo_r11_store_step hc lf j hlf4 hj e s10 hs10pc
                ((hs10pr9 .x10 (by simp)).trans hs9_10) ((hs10pr9 .x11 (by simp)).trans hs9_11)
                ((hs10pr9 .x12 (by simp)).trans hs9_12) ((hs10pr9 .x23 (by simp)).trans hs9_23)
                ((hs10pr9 .x24 (by simp)).trans hs9_24)
            have htpr : RegsPreserved bboR11JClob s t := by
              have h69 : RegsPreserved bboR11JClob s6 s9 := (hs7pr6.sgWeaken (by decide)).sgComp
                (fun r hr => (hs9pr8 r (by intro hm; exact hr (by simp [runChainClob] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))).trans
                  (hs8_r r (fun h => hr (by subst h; decide))))
              exact (hs6pr.sgComp h69).sgComp ((hs10pr9.sgWeaken (by simp)).sgComp (htpr10.sgWeaken (by decide)))
            have hm_7_t : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s7 t := by
              have h1 : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s7 s9 :=
                hs9m8.sgWeaken (by intro rng hrng; simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng
                                   exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)
              have h2 : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s10 t :=
                htm10.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                                   exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)
              exact (h1.trans (sgMemEq_nil_weaken hs10m9)).trans h2
            have hm_all : MemEqOutside [(0x1000, 0x1060), (0x2000, 0x2018), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s t := by
              have ha : MemEqOutside [(0x1000, 0x1060), (0x2000, 0x2018), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s s6 :=
                hs6m.sgWeaken (by intro rng hrng; simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng
                                  exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)
              have hb : MemEqOutside [(0x1000, 0x1060), (0x2000, 0x2018), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s6 s7 :=
                hs7m6.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                                   exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)
              have hc' : MemEqOutside [(0x1000, 0x1060), (0x2000, 0x2018), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s7 t :=
                hm_7_t.sgWeaken (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                                    rcases hrng with rfl | rfl
                                    · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                                    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), le_rfl, le_rfl⟩)
              exact (ha.trans hb).trans hc'
            have ht_narr : NodeAt t ADDR_NARR mid := hs7_narr.of_memEqOutside hm_7_t
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> [right; left] <;> simp [ADDR_NARR] <;> omega)
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> [right; left] <;> simp [ADDR_NARR] <;> omega)
              (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> [right; left] <;> simp [ADDR_NARR] <;> omega)
            refine ⟨_, _, t, by dsimp only [bboR11ActJSym.res]; decide, hblkJ.trans hstSt,
              htpc, ht23, htpr, hm_all, htnd, rfl, ht_narr, ?_, ?_⟩
            · dsimp only [ExecCost.add, bboR11Act1Sym.res, bboR11ActJSym.res] at *; omega
            · dsimp only [ExecCost.add, bboR11Act1Sym.res, bboR11ActJSym.res] at *; omega)
        rw [bind_pure_eq_map]
        exact hfin.conseq (by dsimp only [bboR11Act1Sym.res]; omega) (fun _ _ _ h _ => h))
    refine hrun2.conseq (by dsimp only [bboR11JHdrSym.res, bboR11Act0Sym.res]; omega) ?_
    rintro t res c ⟨_, mid, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hst1, hcyc1, _, _⟩, _, rfl⟩, _,
      ⟨htpc, ht23, htpr, htm, htnd, hres2, htnarr, hst2, hcyc2⟩, _, rfl⟩ _
    refine ⟨htpc, ht23, htpr, htm, htnd, fun g hg => by rw [hres2] at hg; cases hg; exact htnarr,
      fun hne => absurd rfl hne, fun _ => by rw [hres2]; rfl, ?_, ?_⟩
    · dsimp only [ExecCost.add, bboR11JHdrSym.res, bboR11Act0Sym.res] at *; omega
    · dsimp only [ExecCost.add, bboR11JHdrSym.res, bboR11Act0Sym.res] at *
      have hmul : (21 + ORACLE_QUERY_RISCV_CYCLES) * (19 - d2) + (21 + ORACLE_QUERY_RISCV_CYCLES) * d2 =
          (21 + ORACLE_QUERY_RISCV_CYCLES) * 19 := by rw [← Nat.mul_add, Nat.sub_add_cancel hd2]
      omega
  · -- Branch B: activeLeaf ≠ some lf (full 19-step chain, no save)
    simp only [hhit, ↓reduceIte, bgsGuardWithSave, capL]
    have hne_w : BitVec.ofNat 64 lf ≠ optActiveWord activeLeaf :=
      mt (optActiveWord_eq_iff activeLeaf lf (by omega) (fun al h => lt_trans (hact al h) (by decide))).mp hhit
    have hs3pc : s3.pc = base + 0x160#64 := by
      rw [SymState.toState_pc]; dsimp only [bboR11JHdrSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs2_24, hs2_19]; simp [hne_w])]
      dsimp only [E.eval]; exact bv_reloc_off base 0xf0#64 0x1070#64 0x160#64 (by decide)
    have hblkFl := symRun_reloc bboR11FullSym bboIndepR11Full (CodeAt.sub hc.bbo 88 5 (by decide)) s3 hs3pc (by trivial)
    set s4 := bboR11FullSym.res.st.toState s3 (bboR11FullSym.res.pc.eval s3 + ((base + 0x160#64) - 0x1000#64))
    have hs4pc : s4.pc = base + 0x174#64 := by
      rw [SymState.toState_pc]; dsimp only [bboR11FullSym.res, E.eval]
      exact bv_reloc_off base 0x160#64 0x1014#64 0x174#64 (by decide)
    have hs4m : MemEqOutside [] s s4 := hs3m.trans (memEqOutside_of_sym_empty bboMemR11Full s3 _)
    have hs4pr3 : RegsPreserved [.x13, .x14, .x15, .x16, .x17] s3 s4 := regsPreserved_of_sym bboPresR11Full s3 _
    have hs4pr : RegsPreserved bboR11JClob s s4 := (hs3pr.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide))
    have hcall := Steps.of_jal_ra (by rw [CodeAt.fetch_at hc.bbo 93 0x978ff0ef#32 rfl s4 hs4pc]; rfl :
      fetch image s4 = some (.base (.JAL .x1 0x1ff178#21)))
    set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 0x1ff178#21)
    have hs5pc : s5.pc = SG_PC_run_chain := by change s4.pc + signExtend21 0x1ff178#21 = _; rw [hs4pc]; decide
    have hs5_ra : s5.getReg .x1 = base + 0x178#64 := by change s4.pc + 4#64 = _; rw [hs4pc]; decide
    have hs5_r : ∀ r : Reg, r ≠ .x1 → s5.getReg r = s4.getReg r := fun r hr => by
      change ((s4.setReg .x1 _).setPC _).getReg r = _; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
    have hrc := runChain_spec hc.rc s5 hs5pc KIND_BGS_GUARD 11 lf 2 (bgsWord1 pos 0 owner) 0 19 true (seedNode seed) (by decide)
      ((hs5_r .x10 (by decide)).trans ((hs4pr3 .x10 (by simp)).trans hs3_10))
      ((hs5_r .x11 (by decide)).trans ((hs4pr3 .x11 (by simp)).trans hs3_11))
      ((hs5_r .x12 (by decide)).trans ((hs4pr3 .x12 (by simp)).trans hs3_12))
      ((hs5_r .x13 (by decide)).trans (by rw [SymState.toState_getReg]; dsimp only [bboR11FullSym.res, RegFile.get, E.eval]; exact hs3_25))
      ((hs5_r .x14 (by decide)).trans (by rw [SymState.toState_getReg]; dsimp only [bboR11FullSym.res, RegFile.get, E.eval]; exact hs3_20))
      ((hs5_r .x15 (by decide)).trans (by rw [SymState.toState_getReg]; rfl))
      ((hs5_r .x16 (by decide)).trans (by rw [SymState.toState_getReg]; rfl))
      ((hs5_r .x17 (by decide)).trans (by rw [SymState.toState_getReg]; rfl))
    rw [hchain_eq] at hrc
    have hrc_p := (SimRun.steps_then (((hstS.trans hblkHdr).trans hblkFl).trans hcall) hrc).map (fun e => (e, (none : Option Node)))
    have hfin := hrc_p.then_steps_var (M := 10)
      (Q := fun t res c =>
        t.pc = base + (if j = 0 then 0xc8#64 else 0x1a0#64) ∧
        t.getReg .x23 = BitVec.ofNat 64 (j + 1) ∧
        RegsPreserved bboR11JClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s t ∧
        NodeAt t (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf)) res.1 ∧
        (∀ g, res.2 = some g → NodeAt t ADDR_NARR g) ∧
        (activeLeaf ≠ some lf → res.2 = none) ∧
        (activeLeaf = some lf → res.2.isSome = true) ∧
        c.steps ≤ 545 ∧
        c.cycles ≤ 545 + 20 * ORACLE_QUERY_RISCV_CYCLES)
      (fun s6 res c6 hP6 _ => by
        obtain ⟨e, ⟨c6', ⟨hs6pc', hs6_10, hs6_11, hs6_12, hs6pr5, hs6m5, hst6, hcyc6, _, _⟩, _, rfl⟩, rfl⟩ := hP6
        have hs6pc : s6.pc = base + 0x178#64 := by rw [hs6pc', hs5_ra]; decide
        have hs6_23 : s6.getReg .x23 = BitVec.ofNat 64 j := (hs6pr5 .x23 (by decide)).trans ((hs5_r .x23 (by decide)).trans ((hs4pr3 .x23 (by simp)).trans hs3_23))
        have hs6_24 : s6.getReg .x24 = BitVec.ofNat 64 lf := (hs6pr5 .x24 (by decide)).trans ((hs5_r .x24 (by decide)).trans ((hs4pr3 .x24 (by simp)).trans hs3_24))
        obtain ⟨t, hstSt, htpc, ht23, htpr6, htm6, htnd⟩ :=
          bbo_r11_store_step hc lf j hlf4 hj e s6 hs6pc hs6_10 hs6_11 hs6_12 hs6_23 hs6_24
        have htpr : RegsPreserved bboR11JClob s t :=
          (hs4pr.sgComp (fun r hr => (hs6pr5 r (by intro hm; exact hr (by simp [runChainClob] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))).trans
            (hs5_r r (fun h => hr (by subst h; decide))))).sgComp (htpr6.sgWeaken (by decide))
        have htm : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s t := by
          have h1 : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s s6 :=
            (sgMemEq_nil_weaken hs4m).trans (hs6m5.sgWeaken (by
              intro rng hrng; simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng
              exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩))
          have h2 : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s6 t :=
            htm6.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                              exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩)
          exact h1.trans h2
        refine ⟨10, 10, t, le_rfl, hstSt, htpc, ht23, htpr, htm, htnd, (fun _ h => by cases h),
          fun _ => rfl, fun h => absurd h hhit, ?_, ?_⟩
        · dsimp only [ExecCost.add, bboR11JHdrSym.res, bboR11FullSym.res] at *; omega
        · dsimp only [ExecCost.add, bboR11JHdrSym.res, bboR11FullSym.res] at *; omega)
    rw [bind_pure_eq_map]
    exact hfin.conseq (by dsimp only [bboR11JHdrSym.res, bboR11FullSym.res]; omega) (fun _ _ _ h _ => by simpa [hhit] using h)

end ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon

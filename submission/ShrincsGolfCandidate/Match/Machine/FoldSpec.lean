-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
import ShrincsGolfCandidate.Match.Paired2753
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.Machine.Defs
set_option debug.skipKernelTC true

/-!
# Shared fold interfaces

The active three-tier schedule is specified in `Survive.Fold91` below.
The following statements are retained for the old image links: `run_fold`, `fold_go`, `fold_buf`, `fold_ok`

Lane R proves them from `FoldAt` (and `CodeAt` for `fold_buf`, `fold_ok`), for any image. Lanes L and V use only the statements. `FOLD.md` describes the routines.

* `RunFoldLow`: an ordinary chain (`c < foldA l`) is `htChainM`, as with `run_chain`.
* `RunFoldHigh`: an absorbing chain is `foldChainM`. `es`: the `foldA l` ends of the ordinary chains. The first one (`c = foldA l`) takes them from 0x1610 and `s8` (`EndsIn`) and writes the
  pair blocks (`PairBlk`), also if its count is 0. The others need `PairBlk`, and every call keeps it.
* Own cycles: `foldC l c + 25 n`, and at most `foldC l c + 23 n` steps (`remu` and `mul` cost 4 cycles). The call itself is not counted.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

/-! ### Code -/

/-- `run_fold` at `b`, with `fold_go` behind it (word 79), which jumps to `run_chain` at `rc`. -/
structure FoldAt (image : Image) (b rc : Word) : Prop where
  fold : CodeAt image b CODE_run_fold
  go : ∃ w off, CodeAt image (b + 0x13c#64) [w] ∧ decodeInstruction w = some (.base (.JAL .x0 off)) ∧ b + 0x13c#64 + signExtend21 off = rc
  chain : CodeAt image rc CODE_run_chain

/-! ### Memory -/

/-- Pair block `p`. -/
def pairA (p : Nat) : Nat := 0x3600 + 72 * p

/-- Ends of the ordinary chains, as the first absorbing chain takes them. `es.getD 19 0 = 0` is the missing end of layers 1 and 3. -/
structure EndsIn (s : MachineState) (l : Nat) (es : List Node) : Prop where
  mem : ∀ i < 2 * foldM l, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)
  hi : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf es)

/-- The pair blocks, without the words that every step writes (`pairA p + 8`, `+ 24`, `+ 32`). -/
def PairBlk (s : MachineState) (l tree : Nat) (es : List Node) : Prop := ∀ p < foldM l,
  s.getMem (BitVec.ofNat 64 (pairA p)) = BitVec.ofNat 64 ((nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2) * 2 ^ 41) ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 16)) = BitVec.ofNat 64 tree ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 40)) = nodeLo0 (pairOf es p).1 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 48)) = nodeLo1 (pairOf es p).1 ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 56)) = nodeLo0 (pairOf es p).2 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 64)) = nodeLo1 (pairOf es p).2

/-! ### Statements -/

/-- Arguments of `run_chain` and `run_fold`. -/
structure ChainArgs (s : MachineState) (l tree lf c st n : Nat) (x : Node) : Prop where
  node : NodeRegs s .x10 .x11 .x12 x
  hdr : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0
  tree : s.getReg .x14 = BitVec.ofNat 64 tree
  st : s.getReg .x15 = BitVec.ofNat 64 st
  n : s.getReg .x16 = BitVec.ofNat 64 n
  z : s.getReg .x17 = 0#64

/-- `fold_go`: one jump. -/
def FoldGo (image : Image) (b rc : Word) : Prop :=
  ∀ s : MachineState, s.pc = b + 0x13c#64 → ∃ t, Steps image s 1 1 t ∧ t.pc = rc ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a

/-- `run_fold` at an ordinary chain. -/
def RunFoldLow (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node), s.pc = b → l < 4 → c < foldA l → st + n < 128 → ChainArgs s l tree lf c st n x →
    SimRun image s (htChainM l tree lf c st n x) (32 + 19 * n) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ Ret s t leafClob [(0x1000, 0x1060)] ∧ Cost k (32 + 21 * n) n

/-- Cycles of `run_fold` before and after the loop: the first absorbing chain copies 9 or 10 pairs. -/
def foldC (l c : Nat) : Nat := if c = foldA l then 220 else 44

/-- `run_fold` at an absorbing chain. -/
def RunFoldHigh (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node), s.pc = b → l < 4 → foldA l ≤ c → c < htL l → st + n ≤ htW l - 1 → es.length = foldA l →
    ChainArgs s l tree lf c st n x → (if c = foldA l then EndsIn s l es else PairBlk s l tree es) →
    SimRun image s (foldChainM l tree lf c es st n x) (foldC l c + 23 * n) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (foldC l c + 25 * n) n

/-- `fold_buf`: address of the leaf hash block, and the top bits of the absorbing ends. -/
def FoldBuf (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (L : Nat), s.pc = b → 3 ≤ L → L ≤ 22 → s.getReg .x10 = BitVec.ofNat 64 L →
    ∃ t, Steps image s 7 7 t ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * L) ∧ t.getReg .x24 = s.getReg .x24 >>> (L - 3) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x10, .x24] s t ∧ ∀ a, t.getMem a = s.getMem a

/-- Coverage predicate for the old `fold_ok` instructions, which test the
three circular intervals starting at offsets 0, 3 and 6. -/
def legacyFoldCoverage (l : Nat) (ds : List Nat) : Prop :=
  let a := foldA l
  let m := foldM l
  let d₀ := ds.getD a 0
  let d₁ := ds.getD (a + 1) 0
  let d₂ := ds.getD (a + 2) 0
  (3 ≤ d₀ ∨ m - 3 ≤ d₂ ∨ m ≤ d₁) ∧
  (3 ≤ d₁ ∨ 6 ≤ d₀ ∨ m ≤ d₂) ∧
  (m - 6 ≤ d₂ ∨ m - 3 ≤ d₁ ∨ m ≤ d₀)

instance (l : Nat) (ds : List Nat) : Decidable (legacyFoldCoverage l ds) := by
  unfold legacyFoldCoverage
  infer_instance

/-- `fold_ok`: the legacy rule for the digits at 0x1260. -/
def FoldOk (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l : Nat) (ds : List Nat), s.pc = b → l < 4 → s.getReg .x10 = BitVec.ofNat 64 (htL l) → WDigs s ds (htL l) → (∀ c < htL l, ds.getD c 0 < 2 ^ 64) →
    ∃ t k, k ≤ 37 ∧ Steps image s k k t ∧ (t.getReg .x10 = if legacyFoldCoverage l ds then 3#64 else 0#64) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a

namespace Survive

/-- Prefix of the absorbing schedule, stored as one bit per pair. -/
def foldPrefixMask (r : S54F.Row) (c : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => foldPrefixMask r c d ||| (1 <<< r.schedule c d)

private def halfword (x : Nat) : List Byte := [BitVec.ofNat 8 x, BitVec.ofNat 8 (x / 256)]

/-- A row of the shared table, indexed by the digit read by the verifier.
Address zero is the sentinel for a chain with no remaining steps. -/
def foldTableRow (r : S54F.Row) (i : Nat) : List Byte :=
  let c := r.plain + i
  (List.range (htW r.layer)).flatMap fun d =>
    let address := if d = 0 then 0 else pairA (r.schedule c (d - 1)) + 8
    halfword address ++ halfword (foldPrefixMask r c d)

def foldTable (r : S54F.Row) : List Byte := (List.range 9).flatMap (foldTableRow r)

def paddedFoldTable (r : S54F.Row) : List Byte :=
  let bs := foldTable r
  bs ++ List.replicate ((16 - bs.length % 16) % 16) 0


namespace Fold91

/-! The two loop bodies are position independent. The absorbing loop reads
the low half of the same four-byte cells used by the coverage test. -/

abbrev row91 (l : Fin 4) : S54F.Row :=
  ⟨l, PairedVerify.NewRow.cuts l, if l.val = 0 then 448 else (S54F.package91 l).target⟩

theorem row91_eq (l : Fin 4) : PairedVerify.row l = row91 l := by
  fin_cases l <;> rfl
def tabBase (l : Fin 4) := if l.val % 2 = 0 then RO_FOLD_EVEN else RO_FOLD_ODD
def tabOffset (l : Fin 4) (i d : Nat) := i*(htW l*4)+d*4
def pointerBase (tab : Nat) (l : Fin 4) (c n : Nat) : Word :=
  BitVec.ofNat 64 (tab + tabOffset l (c - (row91 l).plain) n)

abbrev pointer (l : Fin 4) := pointerBase (tabBase l) l

/-- x23 supplies a table in read-only memory. Keygen puts the odd table
at the very end of its image. The other programs share both sections. -/
def Site (tab : Nat) (l : Fin 4) : Prop :=
  tab % 8 = 0 ∧ RO_FOLD_ODD ≤ tab ∧ tab + 9 * (4 * htW l) ≤ MEMORY_BYTES

def hiCode := [0x028f1313#32, 0x00d36333#32]
def ptrCode := [0xffc88893#32, 0xff853383#32, 0x00736333#32]
def storeCode := [0x00653023#32, 0x01c53823#32, 0x01d53c23#32]
def backCode (plain : Bool) :=
  [0x00063e03#32, 0x00863e83#32, 0x01063f03#32, 0x03bf7f33#32,
   0x007e9e93#32, 0x007ede93#32, 0x039f1313#32, 0x006eeeb3#32,
   0x007f5f13#32, 0x019686b3#32, 0xfff80813#32,
   if plain then 0xfa081ee3#32 else 0xfa0816e3#32]

def loopCode (plain : Bool) :=
  hiCode ++ (if plain then [] else 0x0008d503#32 :: ptrCode) ++
  storeCode ++ [0x00000073#32] ++ backCode plain

def plainAt (l : Fin 4) (c : Nat) := decide (c < (row91 l).plain)
def storePC (base : Word) (plain : Bool) := base + if plain then 8#64 else 24#64
def exitPC (base : Word) (plain : Bool) := base + if plain then 72#64 else 88#64
def loopPC (base : Word) (l : Fin 4) (c n : Nat) :=
  if n = 0 then exitPC base (plainAt l c) else base
def stepsPer (plain : Bool) := if plain then 18 else 22
def cyclesPer (plain : Bool) := if plain then 150 else 154
abbrev chRng : List (Nat × Nat) := [(0x1000,0x1060),(0x3600,0x38d0)]
def lowAt (s : MachineState) (a : Nat) (x : Node) : Prop :=
  s.getMem (BitVec.ofNat 64 a) = nodeLo0 x ∧ s.getMem (BitVec.ofNat 64 (a+8)) = nodeLo1 x

def upperPair (x y : Node) : Word :=
  (BitVec.ofNat 64 (nodeHiBit x) <<< 41) ||| (BitVec.ofNat 64 (nodeHiBit y) <<< 42)

structure PairAt (r : S54F.Row) (tree c : Nat) (v : S54F.Table) (i : Nat) (s : MachineState) : Prop where
  treeWord : s.getMem (BitVec.ofNat 64 (pairA i + 16)) = BitVec.ofNat 64 tree
  fst : r.left i < c → lowAt s (pairA i + 40) (r.pair v i).1
  snd : r.pad i ∨ r.left i + 1 < c → lowAt s (pairA i + 56) (r.pair v i).2
  bits : r.left i < c → s.getMem (BitVec.ofNat 64 (pairA i)) =
    upperPair (r.pair v i).1 (if r.left i + 1 < c then (r.pair v i).2 else 0)

abbrev walkRegs : List Reg := [.x6,.x7,.x10,.x13,.x16,.x17,.x28,.x29,.x30]
structure WalkAtBase (tab : Nat) (base : Word) (l : Fin 4) (lf c st n : Nat) (x : Node) (s : MachineState) : Prop where
  pc : s.pc = loopPC base l c n
  regs : NodeRegs s .x28 .x29 .x30 x
  x5 : s.getReg .x5 = 0#64
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0
  x16 : s.getReg .x16 = BitVec.ofNat 64 n
  x25 : s.getReg .x25 = 1#64 <<< 33
  x27 : s.getReg .x27 = 135#64
  src : if c < (row91 l).plain then s.getReg .x10 = 0x1000#64 else s.getReg .x17 = pointerBase tab l c n

abbrev WalkAt (base : Word) (l : Fin 4) := WalkAtBase (tabBase l) base l

def siblings (r : S54F.Row) (v : S54F.Table) (c st : Nat) : List Node :=
  if c < r.plain then [] else
    let pair := r.pair v (r.ix c st)
    [pair.1,pair.2]

def sourceAt (r : S54F.Row) (c st : Nat) : Nat :=
  if c < r.plain then 0x1000 else pairA (r.ix c st) + 8

def Clean (l : Fin 4) (c : Nat) (a : Word) : Prop :=
  (a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat) ∧
  ∀ st, let src := sourceAt (row91 l) c st
        a.toNat ≠ src ∧ a.toNat ≠ src+16 ∧ a.toNat ≠ src+24

def WalkFrame (l : Fin 4) (c : Nat) (s t : MachineState) : Prop :=
  RegsPreserved walkRegs s t ∧ ∀ a, Clean l c a → t.getMem a = s.getMem a

structure BuffersBase (tab : Nat) (l : Fin 4) (tree c : Nat) (v : S54F.Table) (s : MachineState) : Prop where
  ro : DataAt (paddedFoldTable (row91 l)) tab s
  treeWord : s.getMem 0x1008#64 = BitVec.ofNat 64 tree
  zeros : c < (row91 l).plain → ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8*i)) = 0#64
  pairs : ∀ i < (row91 l).m + 3, PairAt (row91 l) tree c v i s


abbrev Buffers (l : Fin 4) := BuffersBase (tabBase l) l

/-- Exact cost for a whole chain or a suffix, including the zero digit.
The caller supplies the start node, step header and remaining count.
Only the header and current node in each payload, and HOUT, may change. -/
def RunChainBase (tab : Nat) (image : Image) (base : Word) (l : Fin 4) (c : Nat) : Prop :=
  ∀ {tree lf : Nat} {v : S54F.Table}, lf < 1024 → c < (row91 l).size →
    ∀ (n st : Nat), st + n = (row91 l).top c →
    ∀ {s : MachineState} {x : Node}, BuffersBase tab l tree c v s → WalkAtBase tab base l lf c st n x s →
    SimRun image s ((row91 l).walkM (address tree lf) v c n st x) (stepsPer (plainAt l c)*n)
      fun t w k => t.pc = exitPC base (plainAt l c) ∧
        NodeRegs t .x28 .x29 .x30 (w ((row91 l).top c)) ∧ WalkFrame l c s t ∧
        k = ⟨stepsPer (plainAt l c)*n,cyclesPer (plainAt l c)*n,n,n⟩

abbrev RunChain (image : Image) (base : Word) (l : Fin 4) := RunChainBase (tabBase l) image base l

/-- All users evaluate exactly the same topologically ordered chain program.
Generation runs full walks. Verification supplies the sent suffix lengths. -/
def runs (l : Fin 4) (tree lf : Nat) (d : S54F.Digits) (x : S54F.Sends) :=
  (row91 l).runM (address tree lf) d x (row91 l).size

theorem verify_eq (l : Fin 4) (tree lf nonce : Nat) (ds : List Nat) (x : S54F.Sends) :
    PairedVerify.foldLeafM l tree lf nonce ds x =
      (runs l tree lf (fun c => ds.getD c 0) x >>= (row91 l).leafM (address tree lf) nonce) := by
  rw [PairedVerify.foldLeafM, row91_eq]; rfl

theorem generate_eq (l : Fin 4) (tree lf : Nat) (co : List Nat) (save : Bool) :
    PairedVerify.NewRow.htLeafM l tree lf co save =
      (runs l tree lf (row91 l).top (startOf l co lf) >>= fun v =>
        pure ((row91 l).roots v, if save then PairedVerify.NewRow.saved l v else [])) := by
  unfold PairedVerify.NewRow.htLeafM
  rw [row91_eq]; rfl

end Fold91
end Survive
end ShrincsGolfCandidate.S2769.Machine

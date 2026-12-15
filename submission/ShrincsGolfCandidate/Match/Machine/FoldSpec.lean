-- PiHiker. Incorporates @yukonautominer's 5,301-byte verifier and
-- the 661-byte signer data suffix from Layr-Labs/shrincs.golf #923
-- (df80167fec8f8269b748f4214737ff42aa03bbb7, Apache-2.0).
import ShrincsGolfCandidate.Match.Machine.Defs
import ShrincsGolfCandidate.Match.Machine.VmSafe

/-!
# Statements of the new routines: `run_fold`, `fold_go`, `fold_buf`, `fold_ok`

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
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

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

/-- `fold_go`: one jump (VM-safe). -/
def FoldGoSafe (image : Image) (b rc : Word) : Prop :=
  ∀ s : MachineState, s.pc = b + 0x13c#64 → ∃ t, SafeSteps image s 1 1 t ∧ t.pc = rc ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a

/-- `run_fold` at an ordinary chain (VM-safe). -/
def RunFoldLowSafe (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node), s.pc = b → l < 4 → c < foldA l → st + n < 128 → ChainArgs s l tree lf c st n x →
    SafeSimRun image s (htChainM l tree lf c st n x) (32 + 19 * n) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ Ret s t leafClob [(0x1000, 0x1060)] ∧ Cost k (32 + 21 * n) n

/-- `run_fold` at an absorbing chain (VM-safe). -/
def RunFoldHighSafe (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node), s.pc = b → l < 4 → foldA l ≤ c → c < htL l → st + n ≤ htW l - 1 → es.length = foldA l →
    ChainArgs s l tree lf c st n x → (if c = foldA l then EndsIn s l es else PairBlk s l tree es) →
    SafeSimRun image s (foldChainM l tree lf c es st n x) (foldC l c + 23 * n) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (foldC l c + 25 * n) n

/-- `fold_buf`: address of the leaf hash block, and the top bits of the absorbing ends (VM-safe). -/
def FoldBufSafe (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (L : Nat), s.pc = b → 3 ≤ L → L ≤ 22 → s.getReg .x10 = BitVec.ofNat 64 L →
    ∃ t, SafeSteps image s 7 7 t ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * L) ∧ t.getReg .x24 = s.getReg .x24 >>> (L - 3) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x10, .x24] s t ∧ ∀ a, t.getMem a = s.getMem a

/-- `fold_ok`: the rule for the digits at 0x1260. -/
def FoldOk (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l : Nat) (ds : List Nat), s.pc = b → l < 4 → s.getReg .x10 = BitVec.ofNat 64 (htL l) → WDigs s ds (htL l) → (∀ c < htL l, ds.getD c 0 < 2 ^ 64) →
    ∃ t k, k ≤ 37 ∧ Steps image s k k t ∧ (t.getReg .x10 = if FoldOK l ds then 3#64 else 0#64) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a

/-! ### VerifyV (`gp`-based compact verifier fold routines) -/

def CODE_fold_bufV : List (BitVec 32) := (CODE_ht_verify.drop 112).take 5
def CODE_fold_okVI : List (BitVec 32) := (CODE_ht_verify.drop 62).take 18

structure FoldAtV (image : Image) (b rc : Word) : Prop where
  fold : CodeAt image b CODE_run_foldV
  adj : rc = b + 0xcc#64
  chain : CodeAt image rc CODE_run_chainV

def RunFoldLowV (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node), s.pc = b → s.getReg .x3 = 0x1000#64 → l < 4 → c < foldA l → st + n < 128 → ChainArgs s l tree lf c st n x →
    SimRun image s (htChainM l tree lf c st n x) (31 + 21 * n) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ Ret s t leafClob [(0x1000, 0x1060)] ∧ Cost k (31 + 23 * n) n

def foldCV (l c : Nat) : Nat := if c = foldA l then 220 else 45

def RunFoldHighV (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node), s.pc = b → s.getReg .x3 = 0x1000#64 → l < 4 → foldA l ≤ c → c < htL l → st + n ≤ htW l - 1 → es.length = foldA l →
    ChainArgs s l tree lf c st n x → (if c = foldA l then EndsIn s l es else PairBlk s l tree es) →
    SimRun image s (foldChainM l tree lf c es st n x) (foldCV l c + 26 * n) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (foldCV l c + 28 * n) n

def FoldBufI (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (L : Nat), s.pc = b → s.getReg .x3 = 0x1000#64 → 3 ≤ L → L ≤ 22 → s.getReg .x20 = BitVec.ofNat 64 L →
    ∃ t, Steps image s 5 5 t ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * L) ∧ t.getReg .x24 = s.getReg .x24 >>> (L - 3) ∧
      t.pc = b + BitVec.ofNat 64 (4 * 5) ∧ RegsPreserved [.x5, .x6, .x10, .x24] s t ∧ ∀ a, t.getMem a = s.getMem a

def FoldOkV (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (l : Nat) (ds : List Nat), s.pc = b → s.getReg .x3 = 0x1000#64 → l < 4 → s.getReg .x10 = BitVec.ofNat 64 (htL l) → s.getReg .x5 = s.getReg .x10 <<< 3 → WDigs s ds (htL l) → (∀ c < htL l, ds.getD c 0 < 2 ^ 64) →
    ∃ t k, k ≤ 18 ∧ Steps image s k k t ∧ t.pc = b + (if FoldOK l ds then 72#64 else 0xfffffffffffff6e8#64) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] s t ∧ ∀ a, t.getMem a = s.getMem a

end ShrincsGolfCandidate.S2769.Machine

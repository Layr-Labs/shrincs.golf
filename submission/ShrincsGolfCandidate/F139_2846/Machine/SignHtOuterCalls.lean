import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterHead
import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterSlots
import ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Requests Digits DigitsCarry Simplex Spec
open Rv Base Images AutoLayout SignGlue
open SignStart (stack)
open KeygenChainStep (SlotAt)
open KeygenMerkleAnswer (AnswerAt)

set_option maxRecDepth 10000

private def stripTwos : Nat → Nat → Nat × Nat
  | 0, n => (n, 0)
  | fuel + 1, n =>
    if n % 2 = 0 then
      let p := stripTwos fuel (n / 2)
      (p.1, p.2 + 1)
    else (n, 0)

private def oddFactorial : Nat → Nat
  | 0 => 1
  | n + 1 => oddFactorial n * (stripTwos 10 (n + 1)).1

private def valuation : Nat → Nat
  | 0 => 0
  | n + 1 => valuation n + (stripTwos 10 (n + 1)).2

private def inverseFrom : Nat → BitVec 128
  | 0 => 0x68bbc8b61389c8abb0afd7def309b427#128
  | n + 1 => inverseFrom n * BitVec.ofNat 128 (stripTwos 10 (526 - n)).1

structure FactorialsAt (s : MachineState) : Prop where
  odd : ∀ n ≤ 526, s.getMem (word (0x9000 + 16 * n) + 8#64) ++
    s.getMem (word (0x9000 + 16 * n)) = BitVec.ofNat 128 (oddFactorial n)
  inv : ∀ n ≤ 526, s.getMem (word (0xb200 + 16 * n) + 8#64) ++
    s.getMem (word (0xb200 + 16 * n)) = inverseFrom (526 - n)
  val : ∀ n ≤ 526, s.getByte (word (0xd400 + n)) = BitVec.ofNat 8 (valuation n)

abbrev factorialRange : List (Nat × Nat) := [(0x9000, 0xd610)]
abbrev calleeClobbers := KeygenTreeBase.callClobbers
abbrev leafFrame : List (Nat × Nat) := [(0x1000, 0x1320), (0xffe000, 0xfff5e0)]
abbrev treeFrame (l : Fin 4) : List (Nat × Nat) :=
  chainRange l :: authRange l :: (0x4000, 0x8000) :: leafFrame
abbrev prefixFrame : List (Nat × Nat) := chainRange 3 :: leafFrame
abbrev unrankFrame : List (Nat × Nat) := [(0xffe000, 0xfff5e0), (0xfff630, 0xfff650)]

abbrev FactorialRun : Prop :=
  ∀ s : MachineState, s.pc = sign_pc_prepare_factorials →
    ∃ k c t, k ≤ 100_000 ∧ c ≤ 100_000 ∧ Steps signImage s k c t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ FactorialsAt t ∧
      RegsPreserved calleeClobbers s t ∧ MemEqOutside factorialRange s t

structure SeedAt (s : MachineState) (seed : Node) : Prop where
  low : s.getMem 0#64 = seed.1
  high : s.getMem 8#64 = seed.2

structure LeafArgs (s : MachineState) (l : Fin 4) (lf : Nat)
    (tree : Word) (digits output mode : Word) : Prop where
  pc : s.pc = sign_pc_wots_leaf
  sp : s.getReg .x2 = stack
  layer : s.getReg .x10 = word l.val
  leaf : s.getReg .x11 = word lf
  treeWord : s.getReg .x12 = tree
  len : s.getReg .x13 = word (htL l)
  last : s.getReg .x14 = word (htW l - 1)
  digits : s.getReg .x15 = digits
  output : s.getReg .x16 = output
  mode : s.getReg .x17 = mode

abbrev LeafRun : Prop :=
  ∀ (s : MachineState) (seed : Node) (l : Fin 4) (lf : Nat) (tree : Word),
    lf < 4096 → tree.toNat < 2 ^ 40 → SeedAt s seed →
    LeafArgs s l lf tree 0#64 0#64 0#64 →
    SimRun signImage s (WotsSignIdeal.leaf seed l lf tree) 1_000_000 (fun t node c =>
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x10 = (packNodeM node).1 ∧ t.getReg .x11 = (packNodeM node).2 ∧
      RegsPreserved calleeClobbers s t ∧ MemEqOutside leafFrame s t ∧ c.cycles ≤ 1_000_000)

def DigitsAt (s : MachineState) (l : Fin 4) (rank : Fin (layerCount l)) : Prop :=
  ∀ j : Fin (htL l), s.getByte (digitsSlot + word j.val) = BitVec.ofNat 8 (unrankWots l rank j)

structure UnrankArgs (s : MachineState) (l : Fin 4) (rank : Fin (layerCount l)) : Prop where
  pc : s.pc = sign_pc_unrank_wots
  sp : s.getReg .x2 = stack
  layer : s.getReg .x10 = word l.val
  rankValue : (s.getReg .x12 ++ s.getReg .x11).toNat = rank.val
  digits : s.getReg .x13 = digitsSlot

abbrev UnrankRun : Prop :=
  ∀ (s : MachineState) (l : Fin 4) (rank : Fin (layerCount l)),
    UnrankArgs s l rank → FactorialsAt s → RodataAt signImage s →
    ∃ k c t, k ≤ 10_000_000 ∧ c ≤ 10_000_000 ∧ Steps signImage s k c t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ DigitsAt t l rank ∧
      RegsPreserved calleeClobbers s t ∧ MemEqOutside unrankFrame s t

abbrev PrefixRun : Prop :=
  ∀ (s : MachineState) (seed : Node) (lf : Nat) (tree : Word)
    (rank : Fin (layerCount 3)),
    lf < 4096 → tree.toNat < 2 ^ 40 → SeedAt s seed → DigitsAt s 3 rank →
    LeafArgs s 3 lf tree digitsSlot (chainSlot 3 0) 1#64 →
    SimRun signImage s (SignWotsPrefixes.chains seed 3 lf tree rank false) 1_000_000 (fun t nodes c =>
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      (∀ j : Fin (htL 3), SlotAt t (chainSlot 3 j.val) (nodes j).1) ∧
      RegsPreserved calleeClobbers s t ∧ MemEqOutside prefixFrame s t ∧ c.cycles ≤ 1_000_000)

structure TreeArgs (s : MachineState) (pos : Nat) (l : Fin 4) (node : NodeM) : Prop where
  pc : s.pc = sign_pc_xmss_sign_tree
  sp : s.getReg .x2 = stack
  layer : s.getReg .x10 = word l.val
  leaf : s.getReg .x11 = leafWord pos l
  tree : s.getReg .x12 = treeWord pos l
  digits : s.getReg .x13 = digitsSlot
  authLow : s.getReg .x14 = (packNodeM node).1
  authHigh : s.getReg .x15 = (packNodeM node).2

structure TreeNodes (l : Fin 4) where
  chains : Fin (htL l) → NodeC
  auth : Fin (authCount l) → NodeM
  root : BitVec 256

def treeNodes (seed : Node) (pos : Nat) (l : Fin 4) (node : NodeM)
    (rank : Fin (layerCount l)) : OracleComp HashSpec (TreeNodes l) := do
  let lf : Fin (2 ^ htH l) := ⟨htLeafIdx pos l, Nat.mod_lt _ (by positivity)⟩
  let tree := htTreeAddr pos l
  let ls ← SignHtLeaves.leaves seed l tree lf.val node rank
  let rows ← SignHtRows.merge l tree (htH l) 0 (fun j => (ls j).node)
  return ⟨(ls lf).prefixes.getD (fun _ => zeroNodeC),
    fun j => loNodeM (rows j.val ((lf.val / 2 ^ (j.val + 1)) ^^^ 1)), rows (htH l - 1) 0⟩

theorem complete_eq (seed : Node) (pos : Nat) (l : Fin 4) (node : NodeM)
    (counter : Nat) (digest : BitVec 256) :
    SignHtLower.complete seed pos l node counter digest =
      (treeNodes seed pos l node (wotsRank l digest) >>= fun n =>
        pure (⟨n.chains, n.auth, carryQuot l node, counter⟩, n.root)) := by
  simp only [treeNodes, bind_assoc, pure_bind]
  rfl

abbrev TreeRun : Prop :=
  ∀ (s : MachineState) (seed : Node) (pos : Nat) (l : Fin 4) (node : NodeM)
    (rank : Fin (layerCount l)),
    l ≠ 3 → pos < BgsCode.BGS_POS → SeedAt s seed → RodataAt signImage s →
    DigitsAt s l rank → TreeArgs s pos l node →
    SimRun signImage s (treeNodes seed pos l node rank) 2_000_000_000
      (fun t (out : TreeNodes l) c =>
        t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
        (∀ j : Fin (htL l), SlotAt t (chainSlot l j.val) (out.chains j)) ∧
        (∀ j : Fin (authCount l), AuthNodeAt t (authSlot l j.val) (out.auth j)) ∧
        AnswerAt t out.root ∧ RegsPreserved calleeClobbers s t ∧
        MemEqOutside (treeFrame l) s t ∧ c.cycles ≤ 2_000_000_000)

/-- Refinements of the RV64 calls used by the outer signer. -/
structure OuterSubroutines : Prop where
  prepare_factorials : FactorialRun
  wots_leaf : LeafRun
  unrank_wots : UnrankRun
  wots_prefix : PrefixRun
  xmss_sign_tree : TreeRun

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

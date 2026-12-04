import ShrincsGolfCandidate.BigRung.M.Tree.STreeFBlocks
import ShrincsGolfCandidate.BigRung.Spec.Program

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREEF

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved SIG read128 lo64 hi64)

abbrev word64 := BitVec.ofNat 64

structure Params where
  sk : SecretKey
  idx : ℕ
  tree : Fin 4
  sel : Fin 128
  rank : ℕ

def Params.slots (p : Params) : ℕ := 2064 + 288 * p.tree
def Params.bits (p : Params) : ℕ := 117 + 11 * p.tree

def Params.leaf (p : Params) (c : ℕ) : Prog (BitVec 128 × List (BitVec 129)) :=
  childKey frozen.child p.sk p.idx (p.tree.val * frozen.n + c)
    (if c = p.sel.val then some (frozen.unrankCodeword p.rank) else none)

def Params.leaves (p : Params) (n : ℕ) := (List.range n).mapM p.leaf

def leafAddr (n : ℕ) : Word := word64 (8192 + 16 * n)
def Prefix (n : ℕ) (a : Word) : Prop := 8192 ≤ a.toNat ∧ a.toNat < 8192 + 16 * n

def Scratch (a : Word) : Prop := (128 ≤ a.toNat ∧ a.toNat < 176) ∨
  (200 ≤ a.toNat ∧ a.toNat < 232) ∨ (512 ≤ a.toNat ∧ a.toNat < 704)

def writeRecords (a : Word) (slot bit : ℕ) (old : Word) : List (BitVec 129) → Word
  | [] => old
  | v :: vs => writeRecords a (slot + 16) (bit + 1)
      (if a = word64 slot then lo64 (lo v) else if a = word64 (slot + 8) then hi64 (lo v)
       else if a = word64 (5328 + 8 * (bit / 64)) then old ||| ((BitVec.ofBool (xbit v)).setWidth 64 <<< (bit % 64))
       else old) vs

def recorded (H : Hash) (p : Params) (a : Word) (old : Word) : Word :=
  if SIG.contains a then writeRecords a p.slots p.bits old (eval H (p.leaf p.sel)).2 else old

def expected (H : Hash) (p : Params) (origin : MachineState) (n : ℕ) (a : Word) : Word :=
  if p.sel.val < n then recorded H p a (origin.getMem a) else origin.getMem a

def FrameAt (H : Hash) (p : Params) (origin s : MachineState) (n : ℕ) : Prop :=
  ∀ a, ¬ Scratch a → ¬ Prefix n a → s.getMem a = expected H p origin n a

def Keys (H : Hash) (p : Params) (s : MachineState) (n : ℕ) : Prop :=
  ∀ j < n, read128 s (leafAddr j) = (eval H (p.leaf j)).1

def childClobbers : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,
  .x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]

def treeClobbers : List Reg := [.x4,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,
  .x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]

def InputMem (origin s : MachineState) : Prop :=
  ∀ a, ¬ Scratch a → ¬ Prefix 128 a → ¬ SIG.contains a → s.getMem a = origin.getMem a

def ChildCall {image : Image} (B : Blocks image) (H : Hash) (p : Params) (origin : MachineState)
    (steps cycles : ℕ → ℕ) : Prop :=
  ∀ c < 128, ∀ s : MachineState, s.pc = B.childEntry → (s.getReg .x4).toNat % 2 = 0 →
    s.getReg .x10 = word64 (p.tree.val * 128 + c) → s.getReg .x11 = (if c = p.sel.val then 1 else 0) →
    s.getReg .x14 = word64 p.slots → s.getReg .x15 = word64 p.bits → s.getReg .x2 = origin.getReg .x2 →
    InputMem origin s → ∃ t, Reaches H image s t (steps c) (cycles c) (qtrace H (p.leaf c)) ∧
      t.pc = s.getReg .x4 ∧ read128 t 200 = (eval H (p.leaf c)).1 ∧ RegsPreserved s t childClobbers ∧
      ∀ a, ¬ Scratch a → t.getMem a = if c = p.sel.val then recorded H p a (s.getMem a) else s.getMem a

structure Head {image : Image} (B : Blocks image) (H : Hash) (p : Params)
    (origin s : MachineState) (n : ℕ) : Prop where
  pc : s.pc = B.entry + (if n = 128 then 116 else 52)
  sel : s.getReg .x19 = word64 p.sel.val
  base : s.getReg .x20 = word64 (p.tree.val * 128)
  count : s.getReg .x21 = word64 n
  slot : s.getReg .x22 = word64 p.slots
  bit : s.getReg .x23 = word64 p.bits
  regs : RegsPreserved origin s treeClobbers
  frame : FrameAt H p origin s n
  keys : Keys H p s n

theorem growRegs {s t : MachineState} {small large : List Reg} (h : RegsPreserved s t small)
    (sub : small ⊆ large) : RegsPreserved s t large := fun r hr => h r (fun hm => hr (sub hm))

theorem joinRegs {s t u : MachineState} {rs : List Reg} (a : RegsPreserved s t rs)
    (b : RegsPreserved t u rs) : RegsPreserved s u rs := fun r hr => (b r hr).trans (a r hr)

theorem input_of_frame {H : Hash} {p : Params} {origin s : MachineState} {n : ℕ} (hn : n ≤ 128)
    (h : FrameAt H p origin s n) : InputMem origin s := by
  intro a hs hl hsig
  rw [h a hs (fun hm => hl ⟨hm.1, by have := hm.2; omega⟩)]
  simp [expected, recorded, hsig]

theorem expected_succ (H : Hash) (p : Params) (origin : MachineState) (n : ℕ) (a : Word) :
    (if n = p.sel.val then recorded H p a (expected H p origin n a) else expected H p origin n a) =
      expected H p origin (n + 1) a := by
  by_cases eq : n = p.sel.val
  · subst n; simp [expected]
  · have same : (p.sel.val < n+1) ↔ p.sel.val < n := by omega
    simp only [if_neg eq, expected, same]

theorem leaf_bounds {n : ℕ} (hn : n < 128) :
    (leafAddr n).toNat = 8192 + 16*n ∧ (leafAddr n + 8).toNat = 8200 + 16*n := by
  have lo : (leafAddr n).toNat = 8192 + 16*n := by
    rw [leafAddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨lo, ?_⟩
  rw [BitVec.toNat_add, lo, show BitVec.toNat (8 : Word) = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem store_addrs {s : MachineState} {n : ℕ} (hn : n < 128) (reg : s.getReg .x21 = word64 n) :
    storeWord s 8192 = leafAddr n ∧ storeWord s 8200 = leafAddr n + 8 := by
  have bound := leaf_bounds hn
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [storeWord, reg, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, bound.1, show BitVec.toNat (8192 : Word) = 8192 from rfl,
      show BitVec.toNat (8200 : Word) = 8200 from rfl, show BitVec.toNat (8 : Word) = 8 from rfl] <;> omega

theorem store_ok {s : MachineState} {n : ℕ} (hn : n < 128) (reg : s.getReg .x21 = word64 n) : StoreOK s := by
  obtain ⟨lo, hi⟩ := store_addrs hn reg
  obtain ⟨valo, vahi⟩ := leaf_bounds hn
  rw [StoreOK, lo, hi]
  refine ⟨?_, ?_, ?_⟩
  · simp [accessValid, rangeValid, MEMORY_BYTES, vahi] <;> omega
  · intro eq
    have bad : 208 = (leafAddr n).toNat := congrArg BitVec.toNat eq
    omega
  · simp [accessValid, rangeValid, MEMORY_BYTES, valo] <;> omega

theorem read_congr {s t : MachineState} (a : Word) (lo : t.getMem a = s.getMem a)
    (hi : t.getMem (a + 8) = s.getMem (a + 8)) : read128 t a = read128 s a := by rw [read128, read128, lo, hi]

theorem record_outside {H : Hash} {p : Params} {a : Word} (h : 8192 ≤ a.toNat) (old : Word) :
    recorded H p a old = old := by
  apply if_neg
  change ¬ (2048 ≤ a.toNat ∧ a.toNat < 5360)
  omega

theorem no_scratch {a : Word} (h : 8192 ≤ a.toNat) : ¬ Scratch a := by unfold Scratch; omega

end ShrincsGolfCandidate.BigRung.M.Tree.STREEF

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.STREEF.expected_succ

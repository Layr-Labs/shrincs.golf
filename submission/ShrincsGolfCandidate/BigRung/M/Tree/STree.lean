import ShrincsGolfCandidate.BigRung.M.Tree.STreeBlocks
import ShrincsGolfCandidate.BigRung.M.Tree.ReduceContract

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved read128 tailBit)
open OTSKEY (nl nw slot0 bit0 entryAddr xd nb)
open REDUCE (WN lvAddr)

abbrev Choice := Option (ℕ × List ℕ)
def machineSel : Choice → ℕ | none => 2^64-1 | some (n,_) => n
def specSel : Choice → ℕ | none => 0 | some (n,_) => n
abbrev ht (i : Fin LAYERS) := (layer i).height
abbrev size (i : Fin LAYERS) := 2 ^ ht i
abbrev base (i : Fin LAYERS) (s : MachineState) := (s.getReg .x11).toNat * size i
abbrev pathStart (i : Fin LAYERS) := slot0 i + 16 * nl i
def pathPtr (i : Fin LAYERS) : Choice → Word | none => 0 | some _ => WN (pathStart i)

def leaf (i : Fin LAYERS) (s : MachineState) (ch : Choice) (y : ℕ) :=
  otsKey (frozen.layer i) (skOf s) i (base i s+y) (if y = specSel ch then ch.map Prod.snd else none)
abbrev key (H : Hash) (i : Fin LAYERS) (s : MachineState) (ch : Choice) (y : ℕ) := (eval H (leaf i s ch y)).1
abbrev leaves (H : Hash) (i : Fin LAYERS) (s : MachineState) (ch : Choice) := (List.range (size i)).map (key H i s ch)
abbrev words (i : Fin LAYERS) (s : MachineState) (e y : ℕ) := onodeWord i e (base i s / 2^e + y)
def prog (i : Fin LAYERS) (s : MachineState) (ch : Choice) :=
  otsTree (frozen.layer i) (skOf s) i (s.getReg .x11).toNat (specSel ch) (ch.map Prod.snd)

structure Pre (i : Fin LAYERS) (ch : Choice) (s : MachineState) : Prop where
  s5 : s.getReg .x21 = entryAddr i
  loaded : Image.LayerLoaded i s
  tau : ((s.getReg .x11).toNat+1)*size i ≤ 2^40
  selected : s.getReg .x12 = WN (machineSel ch)
  path : s.getReg .x13 = pathPtr i ch
  cb48 : s.getMem 176 = 0
  cb56 : s.getMem 184 = 0
  pbz : ∀ j < 6, s.getMem (WN (1232+8*j)) = 0
  nbz : ∀ j < 3, s.getMem (WN (232+8*j)) = 0
  record : ∀ n ds, ch = some (n,ds) → n < size i ∧ ds = (List.range (nl i)).map (xd s) ∧ ∀ c < nl i, xd s c < nw i
  link : (s.getReg .x3).toNat % 2 = 0

def clob : List Reg := [.x4,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,
  .x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]
def scratch (i : Fin LAYERS) (a : Word) : Prop :=
  (128 ≤ a.toNat ∧ a.toNat < 192) ∨ (832 ≤ a.toNat ∧ a.toNat < 848+16*nl i) ∨ (200 ≤ a.toNat ∧ a.toNat < 232)
def sigPart (i : Fin LAYERS) (a : Word) : Prop :=
  (slot0 i ≤ a.toNat ∧ a.toNat < pathStart i) ∨ (5328 ≤ a.toNat ∧ a.toNat < 5360)
def lvPrefix (n : ℕ) (a : Word) : Prop := 8192 ≤ a.toNat ∧ a.toNat < 8192+16*n
def LeafWr (i : Fin LAYERS) (ch : Choice) (n : ℕ) (a : Word) : Prop :=
  scratch i a ∨ lvPrefix n a ∨ (machineSel ch < n ∧ sigPart i a)
def Wr (i : Fin LAYERS) (ch : Choice) (a : Word) : Prop :=
  (LeafWr i ch (size i) a ∧ ¬ (176 ≤ a.toNat ∧ a.toNat < 192)) ∨ (Rv.NB.sub 0 40).contains a ∨
    (ch.isSome = true ∧ pathStart i ≤ a.toNat ∧ a.toNat < pathStart i + 16*ht i)

structure Recorded (i : Fin LAYERS) (s t : MachineState) (vs : List (BitVec 129)) : Prop where
  slots : ∀ c < nl i, read128 t (WN (slot0 i+16*c)) = lo (vs.getD c 0)
  bits : ∀ b < 256, tailBit t b = (tailBit s b || (decide (bit0 i ≤ b ∧ b < bit0 i+nl i) && xbit (vs.getD (b-bit0 i) 0)))

structure Post (H : Hash) (i : Fin LAYERS) (ch : Choice) (s t : MachineState) : Prop where
  root : read128 t (lvAddr 0) = (eval H (prog i s ch)).1
  records : ch.isSome = true → Recorded i s t (eval H (prog i s ch)).2.1
  path : ch.isSome = true → ∀ e < ht i, read128 t (WN (pathStart i+16*e)) = (eval H (prog i s ch)).2.2.getD e 0
  frame : ∀ a, ¬ Wr i ch a → t.getMem a = s.getMem a
  cb48 : t.getMem 176 = 0
  cb56 : t.getMem 184 = 0
  regs : RegsPreserved s t clob

abbrev otsK (i : Fin LAYERS) := 12+nl i*(61+15*(nw i-1))+3+4+1
abbrev otsC (i : Fin LAYERS) := 12+nl i*(190+144*(nw i-1))+3+(3+130*nb i)+1
def leafCost (i : Fin LAYERS) (ch : Choice) (cost n : ℕ) := (17+cost)*n + if machineSel ch < n then nl i*17 else 0
def total (i : Fin LAYERS) (ch : Choice) (cost rate : ℕ) :=
  5+leafCost i ch cost (size i)+4+10+(3+ht i*(10+(if ch.isSome then 9 else 0))+rate*(size i-1))+1
abbrev steps (i : Fin LAYERS) (ch : Choice) := total i ch (otsK i) 38
abbrev cycles (i : Fin LAYERS) (ch : Choice) := total i ch (otsC i) 167

structure Inv (H : Hash) (i : Fin LAYERS) (s : MachineState) (ch : Choice) (n : ℕ) (t : MachineState) : Prop where
  x18 : t.getReg .x18 = WN (machineSel ch)
  x19 : t.getReg .x19 = pathPtr i ch
  x22 : t.getReg .x22 = WN n
  x23 : t.getReg .x23 = WN (base i s)
  regs : RegsPreserved s t clob
  lv : ∀ j < n, read128 t (lvAddr j) = key H i s ch j
  frame : ∀ a, ¬ LeafWr i ch n a → t.getMem a = s.getMem a
  cb48 : t.getMem 176 = 0
  cb56 : t.getMem 184 = 0
  recorded : machineSel ch < n → Recorded i s t (eval H (leaf i s ch (machineSel ch))).2

theorem bounds : ∀ i : Fin LAYERS, ht i ≤ 10 ∧ size i ≤ 1024 ∧ 2048 ≤ slot0 i ∧
    pathStart i + 16*ht i ≤ 5328 ∧ pathStart i % 8 = 0 ∧ nl i ≤ 24 := by decide

theorem machineSel_lt {i : Fin LAYERS} {s : MachineState} {ch : Choice} (p : Pre i ch s) : machineSel ch < 2^64 := by
  cases ch with
  | none => decide
  | some pair => obtain ⟨sel,ds⟩ := pair; have := (p.record _ _ rfl).1; have := (bounds i).2.1; change sel < _; omega

theorem entry_height (i : Fin LAYERS) (t : MachineState) (hx : t.getReg .x21 = entryAddr i) (hl : Image.LayerLoaded i t) :
    t.getMem (t.getReg .x21+8) = WN (ht i) := by
  have eq := OTSKEY.entry_mem i t hx hl 1 (by decide)
  exact eq

theorem outside_leaf (i : Fin LAYERS) (ch : Choice) (n : ℕ) (hn : n ≤ size i) (a : Word)
    (ha : a.toNat < 128 ∨ (232 ≤ a.toNat ∧ a.toNat < 832) ∨ (1232 ≤ a.toNat ∧ a.toNat < 2048) ∨ 24576 ≤ a.toNat) :
    ¬ LeafWr i ch n a := by
  obtain ⟨_, lim, lo, hi, _, nl24⟩ := bounds i
  simp only [LeafWr, scratch, lvPrefix, sigPart, pathStart] at *; omega

theorem prog_parts (H : Hash) (i : Fin LAYERS) (s : MachineState) (ch : Choice) :
    let L := leaves H i s ch
    let vals := (List.range (size i)).map (fun y => eval H (leaf i s ch y))
    qtrace H (prog i s ch) = (List.range (size i)).flatMap (fun y => qtrace H (leaf i s ch y)) ++
      qtrace H (climbAll (words i s) 0 (ht i) L) ∧
    eval H (prog i s ch) = ((REDUCE.lev H (words i s) L (ht i)).getD 0 0, (vals.getD (specSel ch) (0,[])).2,
      (List.range (ht i)).map fun e => (REDUCE.lev H (words i s) L e).getD ((specSel ch / 2^e) ^^^ 1) 0) := by
  intro L vals
  have height : (frozen.layer i).h = ht i := by rw [frozen_layer]; rfl
  unfold prog otsTree tree
  simp only [height, qtrace_bind, eval_bind, qtrace_mapM, eval_mapM, qtrace_pure, eval_pure, List.append_nil,
    List.map_map]
  let levelsP := eval H (climbAll (words i s) 0 (ht i) L)
  change _ ∧ ((levelsP.getD (ht i) []).getD 0 0, (vals.getD (specSel ch) (0,[])).2,
    (List.range (ht i)).map (fun e => (levelsP.getD e []).getD ((specSel ch / 2^e) ^^^ 1) 0)) = _
  refine ⟨rfl, ?_⟩
  have levels := (REDUCE.climbAll_spec H (words i s) L (ht i) 0).2
  simp only [Nat.zero_add] at levels
  change levelsP = _ at levels
  rw [levels, REDUCE.rangeAt _ _ (Nat.lt_succ_self _)]
  congr 2
  apply List.map_congr_left; intro e he
  rw [REDUCE.rangeAt _ _ (show e < ht i+1 by have := List.mem_range.mp he; omega)]

end ShrincsGolfCandidate.BigRung.M.Tree.STREE

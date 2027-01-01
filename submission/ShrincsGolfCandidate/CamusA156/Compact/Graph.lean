-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Meter
import ShrincsGolfCandidate.CamusA156.Compact.Probe

/-! A finite relational control-flow graph. Points carry old and new instruction
    indices, and a bound on the remaining additive cycle overhead. Both code
    lists are recovered from the same rows. Search only needs to be sound. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace A156.Shrink
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open A156.Sign

structure Point where
  x : Nat
  y : Nat
  credit : Nat
  deriving DecidableEq, Repr

structure Proc where
  entry : Nat
  gain : Nat
  text : Code

abbrev Book := List Proc

def lookup (lib : Book) (n : Nat) : Proc := lib[n]?.getD ⟨0, 0, []⟩

theorem lookup_mem {lib : Book} {n : Nat} (ok : n < lib.length) : lookup lib n ∈ lib := by
  rw [lookup, List.getElem?_eq_getElem ok]
  exact List.getElem_mem ..

inductive Action where
  | lit (r : Reg) (u w : BitVec 12)
  | find (dest : Point)
  | run (xs : Code)
  | pay (first : Nat) (more : Charges)
  | load (x y : Reg)
  | system
  | goto (dest : Point)
  | test (op : Test) (x y : Reg) (dest : Point)
  | call (idx : Nat)

structure Line where
  pos : Point
  op : Action

def Line.src (lib : Book) (r : Line) : Code :=
  match r.op with
  | .lit r u w => Literal.long r u w
  | .find _ => Probe.old
  | .run xs => xs
  | .pay n cs => oldBill n cs
  | .load x y => [fromStack x y]
  | .system => [.ECALL]
  | .goto t => [.JAL .x0 (atDist r.pos.x t.x)]
  | .test f x y _ => [f.code x y]
  | .call idx => (lookup lib idx).text

def Line.dst (lib : Book) (base : Nat) (r : Line) : Code :=
  match r.op with
  | .lit r u w => Literal.short r u w
  | .find _ => Probe.rolled
  | .run xs => xs
  | .pay n cs => newBill n cs
  | .load x y => restore x y
  | .system => [.ECALL]
  | .goto t => [.JAL .x0 (atDist r.pos.y t.y)]
  | .test f x y _ => [f.code x y]
  | .call idx => [link (base+r.pos.y) (lookup lib idx).entry]

/-- A short binary index over the physical listing, to avoid quadratic label search. -/
inductive Page where
  | leaf (xs : List Line)
  | split (pivot : Nat) (l r : Page)

def Page.lines : Page → List Line
  | .leaf xs => xs
  | .split _ l r => l.lines ++ r.lines

def Page.has (p : Point) : Page → Bool
  | .leaf xs => xs.any fun r ↦ r.pos == p
  | .split v l r => if p.x < v then l.has p else r.has p

theorem Page.has_mem {p : Point} {tree : Page} (ok : tree.has p = true) :
    ∃ r ∈ tree.lines, r.pos = p := by
  induction tree with
  | leaf xs =>
    simpa only [Page.has, Page.lines, List.any_eq_true, beq_iff_eq] using ok
  | split v l r il ir =>
    rw [Page.has] at ok
    rw [Page.lines]
    split at ok
    · obtain ⟨row, mem, eq⟩ := il ok
      exact ⟨row, List.mem_append_left _ mem, eq⟩
    · obtain ⟨row, mem, eq⟩ := ir ok
      exact ⟨row, List.mem_append_right _ mem, eq⟩

def OpOK (lib : Book) (base : Nat) (main : Bool) (hit : Point → Bool)
    (p q : Point) : Action → Bool
  | .lit r u w => ordinaryReg r && (r != .x0) && Literal.check u w &&
      decide (q.credit + (Literal.short r u w).length ≤ p.credit + 3)
  | .find t => hit t && decide (t.x = p.x+564 ∧ t.y = p.y+47 ∧
      t.credit+4 ≤ p.credit ∧ q.credit+4 ≤ p.credit)
  | .run xs => !xs.isEmpty && xs.all plain && decide (q.credit ≤ p.credit)
  | .pay n cs => safeCharges cs && decide (n + extra cs ≤ 2048 ∧
      q.credit ≤ p.credit + 2 * cs.length)
  | .load x y => main && ordinaryReg x && ordinaryReg y && decide (q.credit + 2 ≤ p.credit)
  | .system => decide (q.credit ≤ p.credit)
  | .goto t => hit t && near p.x t.x && near p.y t.y && decide (t.credit ≤ p.credit)
  | .test _ x y t => hit t && ordinaryReg x && ordinaryReg y &&
      decide (t.x = p.x+2 ∧ t.y = p.y+2 ∧ t.credit ≤ p.credit ∧ q.credit ≤ p.credit)
  | .call idx =>
      let r := lookup lib idx
      main && decide (idx < lib.length) && near (base+p.y) r.entry &&
        decide (1 ≤ p.credit ∧ q.credit + 2 ≤ p.credit + r.gain)

def begins (last : Point) : List Line → Point
  | [] => last
  | r :: _ => r.pos

def checked (lib : Book) (base : Nat) (main : Bool) (hit : Point → Bool)
    (last : Point) : List Line → Bool
  | [] => true
  | r :: rs =>
    let q := begins last rs
    decide (q.x = r.pos.x + (r.src lib).length ∧ q.y = r.pos.y + (r.dst lib base).length) &&
      OpOK lib base main hit r.pos q r.op && checked lib base main hit last rs

structure Graph where
  tree : Page
  finish : Point

def Graph.target (u : Graph) (p : Point) := (p == u.finish) || u.tree.has p
def Graph.source (lib : Book) (u : Graph) := u.tree.lines.flatMap (Line.src lib)
def Graph.image (lib : Book) (base : Nat) (u : Graph) :=
  u.tree.lines.flatMap (Line.dst lib base)

def Graph.check (lib : Book) (base : Nat) (main : Bool) (start : Nat) (u : Graph) : Bool :=
  !u.tree.lines.isEmpty && (begins u.finish u.tree.lines == ⟨0, 0, start⟩) &&
    checked lib base main u.target u.finish u.tree.lines

theorem Graph.lengths {u : Graph} {lib : Book} {base start : Nat} {main : Bool}
    (ok : u.check lib base main start = true) :
    (u.source lib).length = u.finish.x ∧ (u.image lib base).length = u.finish.y := by
  simp only [Graph.check, Bool.and_eq_true, beq_iff_eq] at ok
  have aux (rs : List Line) (v : checked lib base main u.target u.finish rs = true) :
      (begins u.finish rs).x + (rs.flatMap (Line.src lib)).length = u.finish.x ∧
      (begins u.finish rs).y + (rs.flatMap (Line.dst lib base)).length = u.finish.y := by
    induction rs with
    | nil => exact ⟨rfl, rfl⟩
    | cons r rs ih =>
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at v
      obtain ⟨⟨⟨ex, ey⟩, _⟩, tail⟩ := v
      specialize ih tail
      simp only [begins, List.flatMap_cons, List.length_append]
      omega
  simpa only [Graph.source, Graph.image, ok.1.2, Nat.zero_add] using aux _ ok.2

/-- The helper contract is polymorphic in its caller, source address and fuel. -/
def Callable (b : Image) (r : Proc) : Prop :=
  ∀ (a : Image) (h : Hash) (i j k d : Nat),
    Located a i r.text → Here b j (link j r.entry) → near j r.entry = true → 1 ≤ d → 2 ≤ d + r.gain →
    (∀ t g z, g < 2^36 → Refines a b h k (d + r.gain - 2)
      (stamp t (i+r.text.length) g stack) (stamp t (j+1) g z)) →
    ∀ s g z, g < 2^36 →
      Refines a b h (k+1) d (stamp s i g stack) (stamp s j g z)

structure Context where
  a : Image
  b : Image
  h : Hash
  left : Nat
  right : Nat
  budget : Nat
  lock : Option Word

def At (c : Context) (p : Point) (k : Nat) : Prop :=
  ∀ (s : MachineState) (g : Nat) (z : Word), g < 2^36 →
    (c.lock = none ∨ c.lock = some z) →
    Refines c.a c.b c.h k (c.budget+p.credit)
      (stamp s (c.left+p.x) g stack) (stamp s (c.right+p.y) g z)

theorem At.down {c : Context} {p : Point} {k l : Nat} (a : At c p k) (e : l ≤ k) : At c p l :=
  fun s g z hg hl ↦ (a s g z hg hl).mono e le_rfl

end A156.Shrink

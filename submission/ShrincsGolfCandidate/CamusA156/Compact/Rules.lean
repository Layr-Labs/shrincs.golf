-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Graph

/-! Soundness of one annotated row and then of all instructions in a region. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace A156.Shrink
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open A156.Sign
variable {lib : Book} {c : Context} {p q : Point} {hit : Point → Bool} {k : Nat}

theorem oneRow (r : Line) (available : ∀ r ∈ lib, Callable c.b r)
    (ok : OpOK lib c.right c.lock.isNone hit r.pos q r.op = true)
    (ex : q.x = r.pos.x + (r.src lib).length)
    (ey : q.y = r.pos.y + (r.dst lib c.right).length)
    (left : Located c.a (c.left+r.pos.x) (r.src lib))
    (right : Located c.b (c.right+r.pos.y) (r.dst lib c.right))
    (targets : ∀ t, hit t = true → At c t k) (tail : At c q k) :
    At c r.pos (k+1) := by
  have next (t : MachineState) (g : Nat) (z : Word) (hg : g < 2^36)
      (hz : c.lock = none ∨ c.lock = some z) :
      Refines c.a c.b c.h k (c.budget+q.credit)
        (stamp t (c.left+r.pos.x+(r.src lib).length) g stack)
        (stamp t (c.right+r.pos.y+(r.dst lib c.right).length) g z) := by
    rw [Nat.add_assoc, Nat.add_assoc, ← ex, ← ey]
    exact tail t g z hg hz
  clear ex ey tail
  intro s g z hg hz
  obtain ⟨p, action⟩ := r
  cases action <;> simp only [OpOK, Bool.and_eq_true, decide_eq_true_eq, Line.src,
    Line.dst, List.length_cons, List.length_nil, Bool.not_eq_true'] at ok left right next ⊢
  case lit r u w =>
    obtain ⟨⟨⟨safe, ne⟩, eq⟩, budget⟩ := ok
    exact Literal.fold safe (bne_iff_ne.mp ne) eq left right (e:=c.budget+q.credit)
      (by omega) (fun t ↦ next t g z hg hz)
  case find t =>
    obtain ⟨dest, tx, ty, bt, bq⟩ := ok
    rw [Probe.oldSize, Probe.size] at next
    refine Refines.mono (Probe.roll (d:=c.budget+p.credit-4) left right ?_ ?_)
      le_rfl (by omega)
    · intro v
      have jump := targets t dest v g z hg hz
      rw [tx, ty, ← Nat.add_assoc c.left, ← Nat.add_assoc c.right] at jump
      exact jump.mono le_rfl (by omega)
    · intro v
      exact (next v g z hg hz).mono le_rfl (by omega)
  case run xs =>
    obtain ⟨⟨nonempty, safe⟩, budget⟩ := ok
    have pos : 0 < xs.length := by cases xs <;> simp_all only [List.isEmpty, List.length_cons,
      Bool.true_eq_false, Nat.succ_pos]
    exact (march (s:=s) left right safe (fun t ↦ next t g z hg hz)).mono
      (by omega) (by omega)
  case pay n cs =>
    obtain ⟨safe, small, budget⟩ := ok
    refine bill left right safe small hg ?_
    intro t w hw
    exact (next t w z hw hz).mono le_rfl (by omega)
  case load x y =>
    obtain ⟨⟨⟨main, rx⟩, ry⟩, budget⟩ := ok
    have free : c.lock = none := Option.isNone_iff_eq_none.mp main
    have step := reload (s:=s) (z:=z) rx ry left.head right
      (fun t ↦ next t g stack hg (.inl free))
    exact step.mono le_rfl (by omega)
  case system =>
    exact (hashOrHalt (s:=s) left.head right.head (fun t ↦ next t g z hg hz)).mono
      le_rfl (by omega)
  case goto t =>
    obtain ⟨⟨⟨dest, a⟩, b⟩, budget⟩ := ok
    exact together (go a left.head) (go b right.head) le_rfl
      ((targets t dest s g z hg hz).mono le_rfl (by omega))
  case test f x y t =>
    obtain ⟨⟨⟨dest, rx⟩, ry⟩, tx, ty, bt, bq⟩ := ok
    refine together (forkStep rx ry left.head) (forkStep rx ry right.head) le_rfl ?_
    split
    · have jump := targets t dest s g z hg hz
      rw [tx, ty, ← Nat.add_assoc c.left, ← Nat.add_assoc c.right] at jump
      exact jump.mono le_rfl (by omega)
    · exact (next s g z hg hz).mono le_rfl (by omega)
  case call idx =>
    obtain ⟨⟨⟨main, mem⟩, nearEnough⟩, one, budget⟩ := ok
    have free : c.lock = none := Option.isNone_iff_eq_none.mp main
    have helper := available _ (lookup_mem mem)
    refine helper c.a c.h (c.left+p.x) (c.right+p.y) k (c.budget+p.credit)
      left right.head nearEnough (by omega) (by omega) ?_ s g z hg
    intro t w u hw
    exact (next t w u hw (.inl free)).mono le_rfl (by omega)

theorem follow {last : Point} {rs : List Line} (available : ∀ r ∈ lib, Callable c.b r)
    (ok : checked lib c.right c.lock.isNone hit last rs = true)
    (left : Located c.a (c.left+(begins last rs).x) (rs.flatMap (Line.src lib)))
    (right : Located c.b (c.right+(begins last rs).y) (rs.flatMap (Line.dst lib c.right)))
    (targets : ∀ t, hit t = true → At c t k) (tail : At c last k) :
    At c (begins last rs) k ∧ ∀ r ∈ rs, At c r.pos (k+1) := by
  induction rs with
  | nil => exact ⟨tail, by simp⟩
  | cons r rs ih =>
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨ex, ey⟩, valid⟩, rest⟩ := ok
    rw [begins, List.flatMap_cons, Located.append] at left right
    obtain ⟨hereL, laterL⟩ := left
    obtain ⟨hereR, laterR⟩ := right
    rw [Nat.add_assoc, ← ex] at laterL
    rw [Nat.add_assoc, ← ey] at laterR
    obtain ⟨thenAt, after⟩ := ih rest laterL laterR
    have here := oneRow r available valid ex ey hereL hereR targets thenAt
    refine ⟨here.down (by omega), ?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with eq | later
    · subst e; exact here
    · exact after e later

/-- Induct on source fuel. A backward edge gets the smaller fuel index even when
    it retraces the first row of the helper. -/
theorem graphAt {u : Graph} {start : Nat} (available : ∀ r ∈ lib, Callable c.b r)
    (ok : u.check lib c.right c.lock.isNone start = true)
    (left : Located c.a c.left (u.source lib))
    (right : Located c.b c.right (u.image lib c.right)) (tail : At c u.finish k) :
    At c ⟨0, 0, start⟩ (k+1) := by
  simp only [Graph.check, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨nonempty, origin⟩, valid⟩ := ok
  have l : Located c.a (c.left+(begins u.finish u.tree.lines).x) (u.source lib) := by
    rw [origin]; exact left
  have r : Located c.b (c.right+(begins u.finish u.tree.lines).y)
      (u.image lib c.right) := by rw [origin]; exact right
  have visit : ∀ row ∈ u.tree.lines, At c row.pos (k+1) := by
    induction k with
    | zero =>
      refine (follow available valid l r ?_ tail).2
      intro t _ s g z hg hz
      exact Refines.zero
    | succ k ih =>
      refine (follow available valid l r ?_ tail).2
      intro t ht
      rw [Graph.target, Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht with e | found
      · subst t; exact tail
      · obtain ⟨row, m, rfl⟩ := Page.has_mem found
        exact ih (tail.down (by omega)) row m
  rw [← origin]
  revert visit nonempty
  cases u.tree.lines with
  | nil => simp
  | cons a as => exact fun _ v ↦ v a List.mem_cons_self

structure Routine where
  pc : Nat
  code : Graph

def Routine.summary (r : Routine) : Proc :=
  ⟨r.pc, r.code.finish.credit, r.code.source []⟩

def Routine.words (r : Routine) : Code := r.code.image [] r.pc ++ [back]

theorem Routine.sound {r : Routine} {b : Image}
    (ok : r.code.check [] r.pc false 0 = true) (found : Located b r.pc r.words) :
    Callable b r.summary := by
  intro a h i j k d left call reach budget bound next s g z hg
  let c : Context := ⟨a, b, h, i, r.pc, d-1, some (addr (j+1))⟩
  rw [words, Located.append] at found
  obtain ⟨body, ret⟩ := found
  obtain ⟨width, size⟩ := Graph.lengths ok
  rw [size] at ret
  have done : At c r.code.finish k := by
    intro t w u hw hu
    have e : u = addr (j+1) := by simpa [c, eq_comm] using hu
    subst u
    have goOn := next t w (addr (j+1)) hw
    unfold summary at goOn bound
    dsimp only at goOn bound
    rw [width] at goOn
    exact (inserted (returnStep ret.head) goOn).mono le_rfl (by dsimp [c]; omega)
  have first := graphAt (lib:=[]) (u:=r.code) (start:=0) (fun _ hh ↦ by cases hh)
    (c:=c) ok left body done
  have start := first s g (addr (j+1)) hg (.inr rfl)
  exact (inserted (callStep reach call) start).mono le_rfl (by dsimp [c]; omega)

end A156.Shrink

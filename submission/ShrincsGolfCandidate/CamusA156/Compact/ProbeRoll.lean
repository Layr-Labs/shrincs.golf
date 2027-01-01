-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.ProbeFlags

/-! One iteration. Finite counter checks depend only on the emitted schedule.
    No data-dependent search or load is evaluated by the checker. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace A156.Shrink.Probe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open A156.Sign
variable {a b : Image} {s t : MachineState} {h : Hash}
  {i j g k d p m n : Nat} {z v u : Word} {r : Reg} {inc : BitVec 12}

def turn (inc : BitVec 12) : Code :=
  [.ADDI .x21 .x21 inc, .BLT .x21 .x0 (BitVec.ofInt 13 (-64))]

theorem turnBack (j : Nat) :
    addr (j+16) + signExtend13 (BitVec.ofInt 13 (-64)) = addr j := by
  rw [addr_skip, add_assoc]
  have eq : BitVec.ofNat 64 (4*16) + signExtend13 (BitVec.ofInt 13 (-64)) = 0 := by decide
  rw [eq, add_zero]

theorem advance (atTurn : Located b (j+15) (turn inc))
    (goOn : (v + signExtend12 inc).slt 0 = decide (n ≠ 0))
    (tail : Refines a b h k d t
      (stamp (duo (finalRegs s) (s.getReg .x19) (v + signExtend12 inc))
        (if n = 0 then j+17 else j) g z)) :
    Refines a b h k (d+2) t (stamp (withCounter s v) (j+15) g z) := by
  have x := incr (h:=h) (s:=s) (v:=v) (g:=g) (z:=z) (by decide) (by decide) atTurn.head
  rw [finalRegs, duo_patch] at tail
  refine inserted x (inserted ?_ tail)
  apply stepOf atTurn.tail.head rfl
  let q := stamp (withCounter s (v + signExtend12 inc)) (j+16) g z
  change some (if (v + signExtend12 inc).slt 0 then
    q.setPC (addr (j+16) + signExtend13 (BitVec.ofInt 13 (-64)))
    else q.setPC (addr (j+16) + 4)) = _
  rw [turnBack, ← addr_succ, goOn]
  by_cases e : n = 0 <;> simp only [e, ne_eq, not_true, decide_false, Bool.false_eq_true,
    ↓reduceIte, not_false_eq_true, decide_true] <;> rfl

def tailOld (p n : Nat) := flags ++ [skip (18*n + p + 1)]
def tailNew (m : Nat) (inc : BitVec 12) := branches m ++ turn inc

theorem examine (pathA : Located a (i+13) (tailOld p n))
    (pathB : Located b (j+13) (tailNew m inc))
    (leave : Located b (j+13+m) escape)
    (fit : 18*n + p + 1 < 2^18) (hm : m = 25 ∨ m = 7)
    (goOn : (v + signExtend12 inc).slt 0 = decide (n ≠ 0))
    (yes : ∀ t, Refines a b h k d
      (stamp t (i+18*(n+1)+p) g stack) (stamp t (j+13+m+8) g z))
    (no : ∀ t w, t.getReg .x21 = 0 → Refines a b h k d
      (stamp t (i+18) g stack)
      (stamp (duo t w (v + signExtend12 inc)) (if n = 0 then j+17 else j) g z)) :
    Refines a b h k d (stamp s (i+13) g stack) (stamp (withCounter s v) (j+13) g z) := by
  rw [tailOld, Located.append] at pathA
  rw [tailNew, Located.append] at pathB
  apply oldFlags pathA.1
  refine shortCircuit hm pathB.1 ?_ ?_
  · intro hit
    rw [hit, if_neg (by decide : (1:Word) ≠ 0)]
    refine Refines.mono (original (k:=k) (jump fit pathA.2.head)
      (escapeSteps leave hit ?_)) (by omega) le_rfl
    rw [show i+13+4+(18*n+p+1)=i+18*(n+1)+p by
      omega]
    apply yes
  · intro miss
    rw [if_pos miss]
    exact advance pathB.2 goOn (no _ _ miss)

def oldOne (r : Reg) (idx p n : Nat) : Code :=
  .SRLI .x19 r (BitVec.ofNat 6 idx) :: (middle ++ tailOld p n)

def loop (r : Reg) (m : Nat) (inc : BitVec 12) : Code :=
  .SRL .x19 r .x21 :: (middle ++ tailNew m inc)

variable {idx : Nat}

theorem one (which : r = .x12 ∨ r = .x13)
    (shift : v.toNat % 64 = (BitVec.ofNat 6 idx).toNat)
    (pathA : Located a i (oldOne r idx p n))
    (pathB : Located b j (loop r m inc))
    (leave : Located b (j+13+m) escape)
    (fit : 18*n + p + 1 < 2^18) (hm : m = 25 ∨ m = 7)
    (goOn : (v + signExtend12 inc).slt 0 = decide (n ≠ 0))
    (yes : ∀ t, Refines a b h k d
      (stamp t (i+18*(n+1)+p) g stack) (stamp t (j+13+m+8) g z))
    (no : ∀ t w, t.getReg .x21 = 0 → Refines a b h k d
      (stamp t (i+18) g stack)
      (stamp (duo t w (v + signExtend12 inc)) (if n = 0 then j+17 else j) g z)) :
    Refines a b h (k+1) d (stamp s i g stack) (stamp (duo s u v) j g z) := by
  obtain ⟨l,rh⟩ := shifts (s:=s) (h:=h) (g:=g) (z:=z) (u:=u)
    which shift pathA.head pathB.head
  have ls := Located.append.mp pathA.tail
  have rs := Located.append.mp pathB.tail
  refine together l rh le_rfl
    (togetherCounter ls.1 rs.1 (by decide) (by decide) ?_)
  intro t
  exact examine (i:=i) (j:=j) ls.2 rs.2 leave fit hm goOn yes no
end A156.Shrink.Probe

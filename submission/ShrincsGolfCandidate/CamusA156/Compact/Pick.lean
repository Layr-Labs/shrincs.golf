-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Cells

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign

variable {im : Image} {i j b : Nat} {x y : Reg}
theorem eqStep (f : Here im (b+i) (.BEQ x y (bOff i j))) (ok : close i j = true)
    (s : MachineState) :
    Goes im (b+i) (if s.getReg x = s.getReg y then b+j else b+i+1) s s 1 := by
  simpa only [Cond.holds,beq_iff_eq] using
    branch (b:=b) (cc:=.eq) (x:=x) (y:=y) ok f s
theorem neStep (f : Here im (b+i) (.BNE x y (bOff i j))) (ok : close i j = true)
    (s : MachineState) :
    Goes im (b+i) (if s.getReg x ≠ s.getReg y then b+j else b+i+1) s s 1 := by
  simpa only [Cond.holds,bne_iff_ne] using
    branch (b:=b) (cc:=.ne) (x:=x) (y:=y) ok f s
theorem ltStep (f : Here im (b+i) (.BLTU x y (bOff i j))) (ok : close i j = true)
    (s : MachineState) :
    Goes im (b+i) (if (s.getReg x).toNat < (s.getReg y).toNat then b+j else b+i+1) s s 1 := by
  simpa only [Cond.holds,BitVec.ult_eq_decide,decide_eq_true_eq] using
    branch (b:=b) (cc:=.lt) (x:=x) (y:=y) ok f s

namespace Root
open A156.Fts

def saved : Reg → Bool
 | .x5 | .x6 | .x7 | .x8 | .x9 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 => false
 | _ => true
structure Stable (s t : MachineState) : Prop extends Keep saved s t where
  memory : t.mem = s.mem
structure Round (s : MachineState) (z j acc : Nat) : Prop where
  table : Table s z
  odd : s.getReg .x7 = w (j%2)
  sum : s.getReg .x8 = w acc
  shift : s.getReg .x9 = w (4*j)
  cap : s.getReg .x11 = w 10
  two : s.getReg .x12 = w 2
  ptr : s.getReg .x14 = w (z+68*j)
  stop : s.getReg .x15 = w 24
structure Trial (s : MachineState) (z j acc a p d r : Nat) : Prop where
  base : Round s z j acc
  rank : s.getReg .x5 = w r
  key : s.getReg .x6 = w (2*(a-d)+parity j p d)
  digit : s.getReg .x10 = w d
  less : r ≤ 9441
  limit : d ≤ min 10 a

def probe : Code :=
  [.SLLI .x13 .x6 1,.ADD .x13 .x14 .x13,.LHU .x13 .x13 0]
def advance : Code :=
  [.SUB .x5 .x5 .x13,.SUB .x6 .x6 .x12,.XOR .x6 .x6 .x7,.ADDI .x10 .x10 1]
def pick : Code :=
  [.BEQ .x10 .x11 (bOff 0 11),.BLTU .x6 .x12 (bOff 1 11)] ++
  probe ++ [.BLTU .x5 .x13 (bOff 5 11)] ++ advance ++ [.JAL .x0 (Shrink.atDist 10 0)]
def choices (j a p d : Nat) := rootCount (j+1) (5-j) (a-d) (parity j p d)

variable {s t u : MachineState} {z acc a p d r fuel c : Nat}

theorem Stable.refl : Stable s s := ⟨.refl,rfl⟩
theorem Stable.trans (h : Stable s t) (q : Stable t u) : Stable s u :=
  ⟨h.toKeep.trans q.toKeep,q.memory.trans h.memory⟩

theorem probe_step (loc : Located im b probe) (h : Trial s z j acc a p d r)
    (hj : j < 6) (ha : a ≤ 16) :
    Goes im b (b+3) s (run s probe) 3 ∧ Stable s (run s probe) ∧
    Trial (run s probe) z j acc a p d r ∧ (run s probe).getReg .x13 = w (choices j a p d) ∧
    choices j a p d < 65536 := by
  let q := 2*(a-d)+parity j p d
  have hp : parity j p d < 2 := Nat.mod_lt _ (by decide)
  have read := h.base.table.read hj (show a-d ≤ 16 by omega) hp
  have key : s.getReg .x14 + (s.getReg .x6 <<< 1) + signExtend12 0 =
      w (z+68*j+2*q) := by
    rw [h.base.ptr,h.key,w_shl,w_add,show signExtend12 0 = 0 from rfl,add_zero]
    congr 1
    unfold q
    omega
  refine ⟨straight loc rfl ?_,⟨⟨rfl,?_⟩,rfl⟩,?_,?_,?_⟩
  · refine ⟨rfl,rfl,?_,trivial⟩
    change accessValid (s.getReg .x14 + (s.getReg .x6 <<< 1) + signExtend12 0) 2 = true
    rw [key]
    exact read.1
  · intro x hx
    cases x <;> first | rfl | contradiction
  · exact ⟨⟨h.base.table.copy rfl,h.base.odd,h.base.sum,h.base.shift,h.base.cap,h.base.two,
      h.base.ptr,h.base.stop⟩,h.rank,h.key,h.digit,h.less,h.limit⟩
  · change (s.getHalfword (s.getReg .x14 + (s.getReg .x6 <<< 1) + signExtend12 0)).zeroExtend 64 = _
    rw [key,read_half,read.2]
    rfl
  · unfold choices
    rw [← read.2]
    exact rh_lt _ _

theorem advance_step (loc : Located im b advance) (h : Trial s z j acc a p d r)
    (hj : j < 6) (ha : a ≤ 16) (hd : d < min 10 a)
    (hc : s.getReg .x13 = w c) (low : c ≤ r) :
    Goes im b (b+4) s (run s advance) 4 ∧ Stable s (run s advance) ∧
    Trial (run s advance) z j acc a p (d+1) (r-c) := by
  refine ⟨straight loc rfl ⟨rfl,rfl,rfl,rfl,trivial⟩,⟨⟨rfl,?_⟩,rfl⟩,
    ⟨h.base.table.copy rfl,h.base.odd,h.base.sum,h.base.shift,h.base.cap,h.base.two,
      h.base.ptr,h.base.stop⟩,?_,?_,?_,(Nat.sub_le ..).trans h.less,hd⟩
  · intro x hx
    cases x <;> first | rfl | contradiction
  · change s.getReg .x5 - s.getReg .x13 = _
    rw [h.rank,hc,minus low]
  · change (s.getReg .x6 - s.getReg .x12) ^^^ s.getReg .x7 = _
    rw [h.key,h.base.two,h.base.odd,minus (by omega),
        show 2*(a-d)+parity j p d-2=2*(a-(d+1))+parity j p d by omega]
    exact toggle (by omega) hj
  · change s.getReg .x10 + w 1 = _
    rw [h.digit,w_add]

end Root
end A156.Compact

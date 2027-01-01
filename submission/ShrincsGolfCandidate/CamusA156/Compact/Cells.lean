-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Loader

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Root
open A156.Fts

def cells : List Nat := [0x3000200000001,0x13001000060009,0x42003c00200026,0xaa00a00064006e,0x16d015e00f000ff,0x2b2029e01ea01ff,0x48d04740374038f,0x6f206d4059205b3,0x10828084f,0x4000600020002,0x100013000a000a,0x28002c001c001c,0x500055003c003c,0x8c0092006e006e,0xd800df00b400b4,0x128013001040104,0x170017901520152,0x2000100000001,0x6000400020004,0xc000900060009,0x140010000c0010,0x1e001900140019,0x280023001e0024,0x2e00290026002c,0x30002b002a0030,0x1002a0030,0x1000200010001,0x2000300020002,0x3000400030003,0x4000500040004,0x5000600050005,0x4000500050005,0x3000400040004,0x2000300030003,0x1000000000001,0x1000000000001,0x1000000000001,0x1000000000001,0x1000000000001,0x1,0x0,0x0,0x100000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]

theorem size : cells.length = 51 := rfl

def half (k : Nat) : Nat :=
  (extractHalfword (w (cells.getD (k/4) 0)) (k%4)).toNat

theorem certificate : ∀ j : Fin 6, ∀ a : Fin 17, ∀ p : Fin 2,
    half (34*j.val+2*a.val+p.val) = rootCount (j.val+1) (5-j.val) a.val p.val := by
  decide +kernel

structure Table (s : MachineState) (z : Nat) : Prop where
  space : z+408 ≤ 2^24
  align : z%8=0
  data : Words s z cells

variable {s t : MachineState} {z j a p : Nat}

theorem Table.copy (h : Table s z) (e : t.mem = s.mem) : Table t z :=
  ⟨h.space,h.align,h.data.copy e⟩

theorem Table.read (h : Table s z) (hj : j < 6) (ha : a ≤ 16) (hp : p < 2) :
    accessValid (w (z + 68*j + 2*(2*a+p))) 2 = true ∧
    rh s (z + 68*j + 2*(2*a+p)) = rootCount (j+1) (5-j) a p := by
  have sp := h.space
  have al := h.align
  refine ⟨access (by omega) (by omega),?_⟩
  have cert : half (34*j+2*a+p) = _ := certificate ⟨j,hj⟩ ⟨a,by omega⟩ ⟨p,hp⟩
  rw [← cert,rh_eq (by omega),half]
  let k := 34*j+2*a+p
  have hk : k/4 < cells.length := by rw [size]; unfold k; omega
  rw [show z+68*j+2*(2*a+p)-(z+68*j+2*(2*a+p))%8=z+8*(k/4) by unfold k; omega,
      h.data _ hk,show (z+68*j+2*(2*a+p))%8/2=k%4 by unfold k; omega,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some]

def parity (j p d : Nat) : Nat := (p + if j%2=1 then d else 0) % 2

theorem toggle {k d : Nat} (hk : k < 17) (_hj : j < 6) :
    w (2*k + parity j p d) ^^^ w (j%2) = w (2*k + parity j p (d+1)) := by
  apply BitVec.eq_of_toNat_eq
  unfold parity
  rw [BitVec.toNat_xor,w_nat (by omega),w_nat (by omega),w_nat (by omega)]
  by_cases h : j%2=1
  · simp only [h,↓reduceIte]
    by_cases e : (p+d)%2=0
    · rw [Nat.xor_one_of_even (by exact ⟨k,by omega⟩)]
      omega
    · rw [Nat.xor_one_of_odd (by exact ⟨k,by omega⟩)]
      omega
  · rw [show j%2=0 by omega,Nat.xor_zero]; simp

end Root
end A156.Compact

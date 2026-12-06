import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries
import ShrincsGolfCandidate.F139_2846.Machine.WireSlots

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows (owners)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotValid)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def shape (r : Nat) : Nat := if r = 0 then 0 else if r = 5 then 2 else if r = 11 then 3 else 1

def prefixOffset (r : Fin 12) : Nat := (![0, 4, 8, 12, 16, 20, 25, 29, 33, 37, 41, 45] :
  Fin 12 → Nat) r

def rowBase (r : Nat) : Nat := 0x5000 + 6144 * (r % 2)

def ownerSlot (r o : Nat) : Word := BitVec.ofNat 64 (rowBase r + 24 * o)

def prefixSlot (r : Fin 12) (j : Nat) : Word :=
  BitVec.ofNat 64 (0x2000 + 24 * (prefixOffset r + j))

private theorem rodata_byte (s : MachineState) (hr : RodataAt signImage s) (i : Nat)
    (hi : i < 2264) :
    s.getByte (BitVec.ofNat 64 (0xfff720 + i)) = signImage.data.getD i 0#8 := by
  have he := hr i hi
  rwa [dataBase_sign] at he

theorem offset_table (s : MachineState) (hr : RodataAt signImage s) (r : Fin 12) :
    s.getByte (BitVec.ofNat 64 (0xfffb18 + r.val)) = BitVec.ofNat 8 (prefixOffset r) := by
  have h : 0x3f8 + r.val < 2264 := by have := r.isLt; omega
  have hb : ∀ i : Fin 12,
      signImage.data.getD (0x3f8 + i.val) 0#8 = BitVec.ofNat 8 (prefixOffset i) := by decide +kernel
  have he := rodata_byte s hr _ h
  rw [show 0xfff720 + (0x3f8 + r.val) = 0xfffb18 + r.val by omega] at he
  exact he.trans (hb r)

theorem cap_table (s : MachineState) (hr : RodataAt signImage s) (r : Fin 12) (j : Fin 5) :
    s.getByte (BitVec.ofNat 64 (0xfffb24 + 5 * shape r.val + j.val)) =
      BitVec.ofNat 8 (rowCap r.val j.val) := by
  have hs : shape r.val < 4 := by fin_cases r <;> decide
  have hj := j.isLt
  have hb : ∀ r : Fin 12, ∀ j : Fin 5,
      signImage.data.getD (0x404 + 5 * shape r.val + j.val) 0#8 =
        BitVec.ofNat 8 (rowCap r.val j.val) := by decide +kernel
  have he := rodata_byte s hr (0x404 + 5 * shape r.val + j.val) (by omega)
  rw [show 0xfff720 + (0x404 + 5 * shape r.val + j.val) =
    0xfffb24 + 5 * shape r.val + j.val by omega] at he
  exact he.trans (hb r j)

theorem ownerSlot_valid (r o : Nat) (ho : o < owners r) : SlotValid (ownerSlot r o) := by
  have howners : owners r ≤ 256 := by unfold owners; split <;> decide
  have hw : (ownerSlot r o).toNat = rowBase r + 24 * o := by
    apply bv_ofNat_toNat_of_lt
    unfold rowBase
    omega
  unfold SlotValid
  rw [hw]
  unfold rowBase MEMORY_BYTES
  omega

theorem ownerRows_disjoint (r o i : Nat) (ho : o < 256) (hi : i < 256) :
    (ownerSlot r o).toNat + 24 ≤ (ownerSlot (r + 1) i).toNat ∨
      (ownerSlot (r + 1) i).toNat + 24 ≤ (ownerSlot r o).toNat := by
  unfold ownerSlot rowBase
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem prefix_before_top (r : Fin 12) (j : Nat)
    (hj : j < rowDepth r.val + (if rowHasGuard r.val then 1 else 0)) :
    prefixOffset r + j < 49 := by
  fin_cases r <;>
    simp (config := {decide := true}) [prefixOffset, rowDepth, rowHasGuard] at hj ⊢ <;> omega

theorem prefixSlot_in_wire (r : Fin 12) (j : Nat)
    (hj : j < rowDepth r.val + (if rowHasGuard r.val then 1 else 0)) :
    prefixSlot r j = WireSlots.chainAddr ⟨prefixOffset r + j, by
      have := prefix_before_top r j hj
      change prefixOffset r + j < 136
      omega⟩ := by
  exact (bv_ofNat_add 0x2000 _).symm

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout

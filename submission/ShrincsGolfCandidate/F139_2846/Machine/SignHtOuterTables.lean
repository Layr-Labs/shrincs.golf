import ShrincsGolfCandidate.F139_2846.Machine.SignGlue
import ShrincsGolfCandidate.F139_2846.Machine.SignDigestLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Requests Digits Simplex Spec
open Rv Base Images AutoLayout SignGlue
open SignStart (stack)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

abbrev word := BitVec.ofNat 64

abbrev heightAddr (l : Fin 4) := word (0xfff720 + (40 + 8 * l.val))
abbrev lengthAddr (l : Fin 4) := word (0xfff720 + (72 + 8 * l.val))
abbrev widthAddr (l : Fin 4) := word (0xfff720 + (104 + 8 * l.val))
abbrev divisorAddr (l : Fin 4) := word (0xfff720 + (136 + 8 * l.val))
abbrev stepAddr (l : Fin 4) := word (0xfff720 + (168 + 8 * l.val))
abbrev payloadAddr (l : Fin 4) := word (0xfff720 + (200 + 8 * l.val))
abbrev modulusAddr (l : Fin 4) := word (0xfff720 + (272 + 16 * l.val))
abbrev rankAddr (l : Fin 4) := word (0xfff720 + (1056 + 16 * l.val))

theorem dataByte (s : MachineState) (hr : RodataAt signImage s) (i : Nat)
    (hi : i < 2264) :
    s.getByte (word (0xfff720 + i)) = signImage.data.getD i 0#8 := by
  have he := hr i hi
  rwa [dataBase_sign] at he

theorem dataWord (s : MachineState) (hr : RodataAt signImage s) (i : Nat) (v : Word)
    (ha : i % 8 = 0) (hi : i + 8 ≤ 2264)
    (hv : ∀ j : Fin 8, signImage.data.getD (i + j.val) 0#8 = v.extractLsb' (8 * j.val) 8) :
    s.getMem (word (0xfff720 + i)) = v := by
  let base := word (0xfff720 + i)
  have hn : base.toNat = 0xfff720 + i := bv_ofNat_toNat_of_lt (by omega)
  have h := getMem_of_getByte s base (n := 8) v (by rw [hn]; omega) (by rw [hn]; omega)
    (fun j hj => by
      rw [show base + word j = word (0xfff720 + (i + j)) by
        rw [show base = word (0xfff720 + i) from rfl, bv_ofNat_add, Nat.add_assoc]]
      exact (dataByte s hr _ (by omega)).trans (hv ⟨j, hj⟩))
    0 (by decide)
  simpa [base] using h

structure Tables (s : MachineState) (l : Fin 4) : Prop where
  shift : s.getByte (word (0xfff73c + l.val)) = BitVec.ofNat 8 (htShift l)
  height : s.getMem (heightAddr l) = word (htH l)
  len : s.getMem (lengthAddr l) = word (htL l)
  width : s.getMem (widthAddr l) = word (htW l)
  divisor : s.getMem (divisorAddr l) = word (htT l)
  stride : s.getMem (stepAddr l) = word (step l)
  payload : (s.getMem (payloadAddr l)).toNat = htKt l * htT l
  modulusLo : s.getMem (modulusAddr l) = word (layerCount l)
  modulusHi : s.getMem (modulusAddr l + 8#64) = word (layerCount l / 2 ^ 64)
  rankLo : s.getMem (rankAddr l) = word (htKr l * layerCount l)
  rankHi : s.getMem (rankAddr l + 8#64) = word (htKr l * layerCount l / 2 ^ 64)

private theorem dataWord_table (s : MachineState) (hr : RodataAt signImage s)
    (l : Fin 4) (i d : Nat) (v : Fin 4 → Word)
    (ha : ∀ l : Fin 4, (i + d * l.val) % 8 = 0)
    (hi : ∀ l : Fin 4, i + d * l.val + 8 ≤ 2264)
    (hv : ∀ (l : Fin 4) (j : Fin 8),
      signImage.data.getD (i + d * l.val + j.val) 0#8 = (v l).extractLsb' (8 * j.val) 8) :
    s.getMem (word (0xfff720 + (i + d * l.val))) = v l :=
  dataWord s hr _ _ (ha l) (hi l) (hv l)

theorem tables (s : MachineState) (hr : RodataAt signImage s) (l : Fin 4) : Tables s l := by
  constructor
  · have hh : ∀ l : Fin 4, signImage.data.getD (28 + l.val) 0#8 =
        BitVec.ofNat 8 (htShift l) := by decide +kernel
    simpa only [← Nat.add_assoc] using (dataByte s hr (28 + l.val) (by have := l.isLt; omega)).trans (hh l)
  · exact dataWord_table s hr l 40 8 (fun l => word (htH l)) (by decide) (by decide) (by decide +kernel)
  · exact dataWord_table s hr l 72 8 (fun l => word (htL l)) (by decide) (by decide) (by decide +kernel)
  · exact dataWord_table s hr l 104 8 (fun l => word (htW l)) (by decide) (by decide) (by decide +kernel)
  · exact dataWord_table s hr l 136 8 (fun l => word (htT l)) (by decide) (by decide) (by decide +kernel)
  · exact dataWord_table s hr l 168 8 (fun l => word (step l)) (by decide) (by decide) (by decide +kernel)
  · rw [show s.getMem (payloadAddr l) = word (htKt l * htT l) from
      dataWord_table s hr l 200 8 (fun l => word (htKt l * htT l)) (by decide) (by decide) (by decide +kernel)]
    exact bv_ofNat_toNat_of_lt (by fin_cases l <;> decide)
  · exact dataWord_table s hr l 272 16 (fun l => word (layerCount l)) (by decide) (by decide) (by decide +kernel)
  · have h := dataWord_table s hr l 280 16 (fun l => word (layerCount l / 2 ^ 64))
        (by decide) (by decide) (by decide +kernel)
    rwa [show modulusAddr l + 8#64 = word (0xfff720 + (280 + 16 * l.val)) by fin_cases l <;> decide]
  · exact dataWord_table s hr l 1056 16 (fun l => word (htKr l * layerCount l))
      (by decide) (by decide) (by decide +kernel)
  · have h := dataWord_table s hr l 1064 16 (fun l => word (htKr l * layerCount l / 2 ^ 64))
        (by decide) (by decide) (by decide +kernel)
    rwa [show rankAddr l + 8#64 = word (0xfff720 + (1064 + 16 * l.val)) by fin_cases l <;> decide]

theorem limbs (n : Nat) (h : n < 2 ^ 128) :
    (word (n / 2 ^ 64)).toNat * 2 ^ 64 + (word n).toNat = n := by
  have hh : n / 2 ^ 64 < 2 ^ 64 := by omega
  rw [bv_ofNat_toNat_of_lt hh, BitVec.toNat_ofNat, Nat.mul_comm]
  exact Nat.div_add_mod n (2 ^ 64)

theorem limit_pos (l : Fin 4) (used : Nat) (hu : used ≤ Kq) :
    0 < (Kq + 1 - used) * step l :=
  Nat.mul_pos (by omega) (step_pos l)

theorem limit_bound (l : Fin 4) (used : Nat) :
    (Kq + 1 - used) * step l ≤ 7_067_620 := by
  calc
    _ ≤ (Kq + 1) * step l := Nat.mul_le_mul_right _ (Nat.sub_le ..)
    _ ≤ _ := by fin_cases l <;> decide

theorem used_bound (l : Fin 4) (used j : Nat) (hu : used ≤ Kq)
    (hj : j < (Kq + 1 - used) * step l) :
    used + j / step l ≤ Kq := by
  have := (Nat.div_lt_iff_lt_mul (step_pos l)).2 hj
  omega

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

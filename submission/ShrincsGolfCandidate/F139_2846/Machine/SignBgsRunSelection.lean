import ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgFields
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunSelection

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.OccOwner
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgFields
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgRoundHead (ownerAddr leafAddr)
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgDigit (digitAddr)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows (Selection owners)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private def roundIndex (r : Nat) : Fin 12 := ⟨r % 12, Nat.mod_lt _ (by decide)⟩

def selection (d : HMsgDecoded) : Selection :=
  ⟨fun r => (bgsOwner d (roundIndex r)).addr,
    fun r => selectedLeaf d (roundIndex r),
    fun r j => (selectedDigits d (roundIndex r)).getD j 0⟩

private theorem roundIndex_eq (r : Fin 12) : roundIndex r.val = r :=
  Fin.ext (Nat.mod_eq_of_lt r.isLt)

theorem owner_eq (d : HMsgDecoded) (r : Fin 12) :
    (selection d).owner r.val = (bgsOwner d r).addr := by
  simp only [selection, roundIndex_eq]

theorem leaf_eq (d : HMsgDecoded) (r : Fin 12) :
    (selection d).leaf r.val = selectedLeaf d r := by
  simp only [selection, roundIndex_eq]

theorem digit_eq (d : HMsgDecoded) (r : Fin 12) (j : Nat) :
    (selection d).digit r.val j = (selectedDigits d r).getD j 0 := by
  simp only [selection, roundIndex_eq]

theorem owner_lt (d : HMsgDecoded) (r : Fin 12) :
    (selection d).owner r.val < owners r.val := by
  rw [owner_eq]
  by_cases h : r.val = 0
  · have hr : r = ⟨0, by decide⟩ := Fin.ext h
    subst r
    rw [bgsOwner_zero, initOwner_addr]
    exact d.uInit.isLt
  · simpa only [owners, if_neg h] using (bgsOwner d r).addr_lt

theorem leaf_lt (d : HMsgDecoded) (r : Fin 12) :
    (selection d).leaf r.val < 2 ^ rowDepth r.val := by
  rw [leaf_eq]
  by_cases h : r.val = 11
  · simpa only [selectedLeaf, dif_pos h, rowDepth, if_pos h, show 2 ^ 3 = (8 : Nat) by decide] using d.edge11.isLt
  · simpa only [selectedLeaf, dif_neg h, rowDepth, if_neg h, show 2 ^ 4 = (16 : Nat) by decide] using
      (d.edges11 ⟨r.val, by have := r.isLt; omega⟩).isLt

def width (r : Nat) : Nat := rowDepth r + if rowHasGuard r then 1 else 0

theorem width_eq (r : Fin 12) :
    width r.val =
      SignDecodeHMsgModel.width (SignDecodeHMsgModel.shape r.val) := by
  fin_cases r <;> rfl

theorem digit_le (d : HMsgDecoded) (r : Fin 12) (j : Fin (width r.val)) :
    (selection d).digit r.val j.val ≤ rowCap r.val j.val := by
  rw [digit_eq]
  fin_cases r
  · have h := r0Digit_le d.rk0 j
    fin_cases j <;> exact h
  · have h := rglDigit_le (d.rkGL 0) j
    fin_cases j <;> exact h
  · have h := rglDigit_le (d.rkGL 1) j
    fin_cases j <;> exact h
  · have h := rglDigit_le (d.rkGL 2) j
    fin_cases j <;> exact h
  · have h := rglDigit_le (d.rkGL 3) j
    fin_cases j <;> exact h
  · have h := rgDigit_le d.rkG5 j
    fin_cases j <;> exact h
  · have h := rglDigit_le (d.rkGL 4) j
    fin_cases j <;> exact h
  · have h := rglDigit_le (d.rkGL 5) j
    fin_cases j <;> exact h
  · have h := rglDigit_le (d.rkGL 6) j
    fin_cases j <;> exact h
  · have h := rglDigit_le (d.rkGL 7) j
    fin_cases j <;> exact h
  · have h := rglDigit_le (d.rkGL 8) j
    fin_cases j <;> exact h
  · have h := rlDigit_le d.rkL j
    fin_cases j <;> exact h

theorem owner_byte {s : MachineState} {d : HMsgDecoded} (h : At s d) (r : Fin 12) :
    s.getByte (ownerAddr r.val) = BitVec.ofNat 8 ((selection d).owner r.val) := by
  rw [owner_eq]
  exact (h.round r).owner

theorem leaf_byte {s : MachineState} {d : HMsgDecoded} (h : At s d) (r : Fin 12) :
    s.getByte (leafAddr r.val) = BitVec.ofNat 8 ((selection d).leaf r.val) := by
  rw [leaf_eq]
  exact (h.round r).leaf

theorem digit_byte {s : MachineState} {d : HMsgDecoded} (h : At s d) (r : Fin 12)
    (j : Fin (width r.val)) :
    s.getByte (digitAddr r.val j.val) = BitVec.ofNat 8 ((selection d).digit r.val j.val) := by
  rw [digit_eq]
  exact (h.round r).values j.val (width_eq r ▸ j.isLt)

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunSelection

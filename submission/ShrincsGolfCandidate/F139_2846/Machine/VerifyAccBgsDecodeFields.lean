import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeRound

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeFields

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.OccOwner
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeEntry
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeModel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeRoundHead
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeRound
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeDigit

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def selectedLeaf (d : HMsgDecoded) (r : Fin 12) : Nat :=
  if h : r.val = 11 then d.edge11.val else (d.edges11 ⟨r.val, by omega⟩).val

def selectedDigits (d : HMsgDecoded) (r : Fin 12) : List Nat :=
  if r.val = 0 then r0Digits d.rk0.val
  else if r.val = 5 then rgDigits d.rkG5.val
  else if r.val = 11 then rlDigits d.rkL.val
  else rglDigits (d.rkGL ⟨glRankIdx r.val % 9, Nat.mod_lt _ (by decide)⟩).val

structure RowAt (s : MachineState) (d : HMsgDecoded) (r : Fin 12) : Prop where
  owner : s.getByte (ownerAddr r.val) = BitVec.ofNat 8 (bgsOwner d r).addr
  leaf : s.getByte (leafAddr r.val) = BitVec.ofNat 8 (selectedLeaf d r)
  values : ∀ j < width (shape r.val),
    s.getByte (digitAddr r.val j) = BitVec.ofNat 8 ((selectedDigits d r).getD j 0)

/-- Each named field of the machine's HMsg object, in the verifier caller's
frame at SP + 72. Unused digits and padding carry no specification data. -/
structure At (s : MachineState) (d : HMsgDecoded) : Prop where
  pos : s.getMem digest = BitVec.ofNat 64 d.pos.val
  initialOwner : ∀ j : Fin 4,
    s.getByte (digest + BitVec.ofNat 64 (8 + j.val)) =
      (BitVec.ofNat 64 d.uInit.val).extractLsb' (8 * j.val) 8
  round : ∀ r : Fin 12, RowAt s d r

theorem leaf_decode (w0 w1 w2 w3 : Word) (r : Fin 12) :
    (leafWord w1 r.val).toNat = selectedLeaf (decodeHMsgWords w0 w1 w2 w3) r := by
  rw [leaf_nat]
  by_cases h : r.val = 11
  · simp [selectedLeaf, decodeHMsgWords, h]
  · simp [selectedLeaf, decodeHMsgWords, h]

theorem digits_decode (w0 w1 w2 w3 : Word) (r : Fin 12) :
    digits (shape r.val) 0 (weight (shape r.val)) (rank w2.toNat w3.toNat r.val)
      (width (shape r.val)) = selectedDigits (decodeHMsgWords w0 w1 w2 w3) r := by
  rw [rank_decode w0 w1 w2 w3 r]
  fin_cases r <;> rfl

theorem owner_decode (w0 w1 w2 w3 : Word) (r : Fin 11) :
    let d := decodeHMsgWords w0 w1 w2 w3
    let a := BitVec.ofNat 64 (bgsOwner d ⟨r.val, by change r.val < 12; omega⟩).addr
    ownersNext a (leafWord w1 r.val) =
      BitVec.ofNat 64 (bgsOwner d ⟨r.val + 1, by change r.val + 1 < 12; omega⟩).addr := by
  dsimp only
  let d := decodeHMsgWords w0 w1 w2 w3
  have hr := r.isLt
  have hnot : r.val ≠ 11 := by omega
  have hl := leaf_decode w0 w1 w2 w3 ⟨r.val, by omega⟩
  have he : (leafWord w1 r.val).toNat = (d.edges11 r).val := by
    simpa [selectedLeaf, hnot] using hl
  have hbound := (d.edges11 r).isLt
  have ho : (bgsOwner d ⟨r.val, by change r.val < 12; omega⟩).addr < 256 := by
    let u := bgsOwner d ⟨r.val, by change r.val < 12; omega⟩
    have h₀ := u.older.isLt
    have h₁ := u.recent.isLt
    change u.older.val * 16 + u.recent.val < 256
    omega
  apply BitVec.eq_of_toNat_eq
  rw [owner_next _ _ (he ▸ hbound), he, bv_ofNat_toNat_of_lt
    (show (bgsOwner d ⟨r.val, by change r.val < 12; omega⟩).addr < 2 ^ 64 by omega)]
  change _ = (BitVec.ofNat 64 (bgsOwner d ⟨r.val + 1, by change r.val + 1 < 12; omega⟩).addr).toNat
  rw [bgsOwner_succ d r, Owner.shift_addr, bv_ofNat_toNat_of_lt (by omega)]

theorem owner_addr_nat (r : Fin 12) : (ownerAddr r.val).toNat = 0xfdeed4 + r.val := by
  fin_cases r <;> rfl

theorem leaf_addr_nat (r : Fin 12) : (leafAddr r.val).toNat = 0xfdeee0 + r.val := by
  fin_cases r <;> rfl

def OutsideRow (a : Word) (r : Fin 12) : Prop :=
  a ≠ ownerAddr r.val ∧ a ≠ leafAddr r.val ∧
    ∀ j < width (shape r.val), a ≠ digitAddr r.val j

theorem outside_owner (r j : Fin 12) (h : j ≠ r) : OutsideRow (ownerAddr j.val) r := by
  have hn : j.val ≠ r.val := fun he => h (Fin.ext he)
  have hw : width (shape r.val) ≤ 5 := by fin_cases r <;> decide
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have h' := congrArg BitVec.toNat he
    rw [owner_addr_nat, owner_addr_nat] at h'
    omega
  · intro he
    have h' := congrArg BitVec.toNat he
    rw [owner_addr_nat, leaf_addr_nat] at h'
    omega
  · intro k hk he
    have h' := congrArg BitVec.toNat he
    rw [owner_addr_nat, VerifyAccBgsDecodeDigitLoop.addr_nat _ _ r.isLt (by omega)] at h'
    omega

theorem outside_leaf (r j : Fin 12) (h : j ≠ r) : OutsideRow (leafAddr j.val) r := by
  have hn : j.val ≠ r.val := fun he => h (Fin.ext he)
  have hw : width (shape r.val) ≤ 5 := by fin_cases r <;> decide
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have h' := congrArg BitVec.toNat he
    rw [leaf_addr_nat, owner_addr_nat] at h'
    omega
  · intro he
    have h' := congrArg BitVec.toNat he
    rw [leaf_addr_nat, leaf_addr_nat] at h'
    omega
  · intro k hk he
    have h' := congrArg BitVec.toNat he
    rw [leaf_addr_nat, VerifyAccBgsDecodeDigitLoop.addr_nat _ _ r.isLt (by omega)] at h'
    omega

theorem outside_digit (r j : Fin 12) (h : j ≠ r) (k : Nat) (hk : k < width (shape j.val)) :
    OutsideRow (digitAddr j.val k) r := by
  have hn : j.val ≠ r.val := fun he => h (Fin.ext he)
  have hw : width (shape r.val) ≤ 5 := by fin_cases r <;> decide
  have hw' : width (shape j.val) ≤ 5 := by fin_cases j <;> decide
  have hk' := VerifyAccBgsDecodeDigitLoop.addr_nat j.val k j.isLt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have h' := congrArg BitVec.toNat he
    rw [hk', owner_addr_nat] at h'
    omega
  · intro he
    have h' := congrArg BitVec.toNat he
    rw [hk', leaf_addr_nat] at h'
    omega
  · intro l hl he
    have h' := congrArg BitVec.toNat he
    rw [hk', VerifyAccBgsDecodeDigitLoop.addr_nat _ _ r.isLt (by omega)] at h'
    omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeFields
